// ZenoAim.cpp — Final Build (READ-ONLY)
#define NOMINMAX
#include <windows.h>
#include <commctrl.h>
#include <tlhelp32.h>
#include <gdiplus.h>
#include <iostream>
#include <vector>
#include <cmath>
#include <thread>
#include <mutex>
#include <atomic>
#include <string>
#include <algorithm>
#include <map>

#pragma comment(lib, "gdiplus.lib")
#pragma comment(lib, "comctl32.lib")
#pragma comment(lib, "user32.lib")
#pragma comment(lib, "gdi32.lib")
#pragma comment(lib, "comdlg32.lib")

using namespace Gdiplus;

uintptr_t g_viewMatrix  = 0;
uintptr_t g_entityList  = 0;
uintptr_t g_localPlayer = 0;
uintptr_t g_headBone    = 0x150;
uintptr_t g_rootBone    = 0x150;
uintptr_t g_footBone    = 0;
uintptr_t g_health      = 0x188;
uintptr_t g_team        = 0;
uintptr_t g_name        = 0;
uintptr_t g_weapon      = 0;
uintptr_t g_velocity    = 0;

struct Vector3 { float x, y, z; };
struct Vector2 { float x, y; };
struct Matrix4x4 { float m[4][4]; };

static inline float Distance2D(const Vector2& a, const Vector2& b) {
    float dx = a.x - b.x, dy = a.y - b.y;
    return std::sqrt(dx * dx + dy * dy);
}
static inline float Distance3D(const Vector3& a, const Vector3& b) {
    float dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
    return std::sqrt(dx * dx + dy * dy + dz * dz);
}

struct Settings {
    std::atomic<bool> aimbot{ true }, esp{ true }, tracers{ false };
    std::atomic<bool> distance{ true }, teamColors{ true }, showTeam{ false };
    std::atomic<bool> priorityLowHp{ false }, fovCircle{ true }, skeleton{ true };
    std::atomic<bool> healthBar{ true }, nameEsp{ true }, weaponEsp{ true };
    std::atomic<float> aimFov{ 300.0f }, aimSmooth{ 2.0f }, prediction{ 0.15f };
    std::atomic<int>   boneTarget{ 0 };
    std::atomic<COLORREF> colEnemy{ RGB(255,60,60) }, colAlly{ RGB(60,200,60) };
    std::atomic<COLORREF> colNeutral{ RGB(220,220,220) }, colLock{ RGB(120,80,255) };
    std::atomic<COLORREF> colTracer{ RGB(255,80,120) }, colSkeleton{ RGB(255,255,255) };
    std::atomic<COLORREF> colFov{ RGB(120,80,255) };
    std::atomic<int> vkAimbot{ VK_F1 }, vkEsp{ VK_F2 }, vkTracers{ VK_F3 };
    std::atomic<int> vkFov{ VK_F4 }, vkTeam{ VK_F5 }, vkLowHp{ VK_F6 };
    std::atomic<int> vkMenu{ VK_INSERT }, vkQuit{ VK_END }, vkAimHold{ VK_RBUTTON };
};
static Settings S;

std::atomic<bool> g_running{ true };
HWND g_overlay = nullptr, g_menu = nullptr;
int  g_screenW = 0, g_screenH = 0;

struct EspEntity {
    Vector2 head, root, foot;
    Vector3 worldPos;
    float health, distance;
    bool  isEnemy, isLocked;
    std::string name, weapon;
};
std::mutex g_espMutex;
std::vector<EspEntity> g_espList;

DWORD GetProcessId(const wchar_t* name) {
    DWORD pid = 0; HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPPROCESS, 0);
    if (snap == INVALID_HANDLE_VALUE) return 0;
    PROCESSENTRY32W pe{ sizeof(pe) };
    if (Process32FirstW(snap, &pe)) {
        do { if (_wcsicmp(pe.szExeFile, name) == 0) { pid = pe.th32ProcessID; break; } }
        while (Process32NextW(snap, &pe));
    }
    CloseHandle(snap); return pid;
}
uintptr_t GetModuleBase(DWORD pid, const wchar_t* name, size_t& outSize) {
    uintptr_t base = 0; HANDLE snap = CreateToolhelp32Snapshot(TH32CS_SNAPMODULE | TH32CS_SNAPMODULE32, pid);
    if (snap == INVALID_HANDLE_VALUE) return 0;
    MODULEENTRY32W me{ sizeof(me) };
    if (Module32FirstW(snap, &me)) {
        do { if (_wcsicmp(me.szModule, name) == 0) { base = (uintptr_t)me.modBaseAddr; outSize = me.modBaseSize; break; } }
        while (Module32NextW(snap, &me));
    }
    CloseHandle(snap); return base;
}
template<typename T> T ReadMem(HANDLE p, uintptr_t addr) {
    T out{}; ReadProcessMemory(p, (LPCVOID)addr, &out, sizeof(T), nullptr); return out;
}
bool WorldToScreen(const Vector3& pos, Vector2& out, const Matrix4x4& m, int w, int h) {
    float cw = m.m[3][0]*pos.x + m.m[3][1]*pos.y + m.m[3][2]*pos.z + m.m[3][3];
    if (cw < 0.01f) return false;
    float x = m.m[0][0]*pos.x + m.m[0][1]*pos.y + m.m[0][2]*pos.z + m.m[0][3];
    float y = m.m[1][0]*pos.x + m.m[1][1]*pos.y + m.m[1][2]*pos.z + m.m[1][3];
    out.x = (w / 2.0f) * (1.0f + x / cw);
    out.y = (h / 2.0f) * (1.0f - y / cw);
    return true;
}
void MoveMouse(float dx, float dy) {
    INPUT in{}; in.type = INPUT_MOUSE; in.mi.dx = (LONG)dx; in.mi.dy = (LONG)dy;
    in.mi.dwFlags = MOUSEEVENTF_MOVE; SendInput(1, &in, sizeof(in));
}
static inline Color ToGdi(COLORREF c) { return Color(255, GetRValue(c), GetGValue(c), GetBValue(c)); }

uintptr_t ScanModule(HANDLE hProc, uintptr_t base, size_t moduleSize, const char* pattern, size_t patLen) {
    uintptr_t addr = base;
    uintptr_t end = base + moduleSize;

    while (addr < end) {
        MEMORY_BASIC_INFORMATION mbi;
        if (VirtualQueryEx(hProc, (LPCVOID)addr, &mbi, sizeof(mbi)) == 0) break;
        
        if (mbi.State == MEM_COMMIT && (mbi.Protect & (PAGE_READONLY | PAGE_READWRITE | PAGE_EXECUTE_READ | PAGE_EXECUTE_READWRITE))) {
            std::vector<BYTE> region(mbi.RegionSize);
            SIZE_T bytesRead = 0;
            if (ReadProcessMemory(hProc, mbi.BaseAddress, region.data(), mbi.RegionSize, &bytesRead)) {
                for (size_t i = 0; i <= bytesRead - patLen; ++i) {
                    bool found = true;
                    for (size_t j = 0; j < patLen; ++j) {
                        if (pattern[j] != '\x3F' && region[i + j] != (BYTE)pattern[j]) {
                            found = false; break;
                        }
                    }
                    if (found) return (uintptr_t)mbi.BaseAddress + i;
                }
            }
        }
        addr = (uintptr_t)mbi.BaseAddress + mbi.RegionSize;
    }
    return 0;
}

void AutoResolveOffsets(HANDLE hProc, uintptr_t base, size_t moduleSize) {
    std::cout << "[Auto] Scanning Roblox Engine...\n";

    // 1. FakeDataModel
    const char* sig_datamodel = "\x48\x8B\x0D\x3F\x3F\x3F\x3F\x48\x85\xC9";
    uintptr_t foundDM = ScanModule(hProc, base, moduleSize, sig_datamodel, 10);
    if (foundDM) {
        int32_t rel = 0; ReadProcessMemory(hProc, (LPCVOID)(foundDM + 3), &rel, 4, nullptr);
        g_entityList = (foundDM + 7 + rel) - base;
        std::cout << "  [+] FakeDataModel: 0x" << std::hex << g_entityList << std::dec << "\n";
    } else {
        std::cout << "  [-] FakeDataModel not found.\n";
    }

    // 2. VisualEngine (시도할 패턴 3개)
    uintptr_t foundVE = 0;
    
    // 패턴 1: 48 8B 05 ? ? ? ? 48 8B 88
    const char* sig_ve1 = "\x48\x8B\x05\x3F\x3F\x3F\x3F\x48\x8B\x88";
    foundVE = ScanModule(hProc, base, moduleSize, sig_ve1, 11);
    
    // 패턴 2: 48 8D 35 ? ? ? ? 48 8B 0E 48 85 C9
    if (!foundVE) {
        const char* sig_ve2 = "\x48\x8D\x35\x3F\x3F\x3F\x3F\x48\x8B\x0E";
        foundVE = ScanModule(hProc, base, moduleSize, sig_ve2, 11);
        if (foundVE) {
            // rel 오프셋이 3이 아님 (RIP 상대 주소 계산이 다름)
            int32_t rel = 0; ReadProcessMemory(hProc, (LPCVOID)(foundVE + 3), &rel, 4, nullptr);
            foundVE = (foundVE + 7 + rel);
        }
    }

    // 패턴 3: 48 8B 0D ? ? ? ? 48 8B 01 FF 90
    if (!foundVE) {
        const char* sig_ve3 = "\x48\x8B\x0D\x3F\x3F\x3F\x3F\x48\x8B\x01";
        uintptr_t temp = ScanModule(hProc, base, moduleSize, sig_ve3, 10);
        if (temp) {
            int32_t rel = 0; ReadProcessMemory(hProc, (LPCVOID)(temp + 3), &rel, 4, nullptr);
            foundVE = (temp + 7 + rel);
        }
    }

    if (foundVE) {
        g_viewMatrix = (foundVE - base) + 0x4D0;
        std::cout << "  [+] VisualEngine: 0x" << std::hex << (foundVE - base) << std::dec << "\n";
    } else {
        std::cout << "  [-] VisualEngine not found. (ESP will not render)\n";
    }
}

LRESULT CALLBACK OverlayProc(HWND h, UINT m, WPARAM w, LPARAM l) {
    if (m == WM_DESTROY) { PostQuitMessage(0); return 0; } return DefWindowProcW(h, m, w, l);
}
HWND CreateOverlay() {
    WNDCLASSEXW wc{ sizeof(wc) }; wc.lpfnWndProc = OverlayProc; wc.hInstance = GetModuleHandle(nullptr);
    wc.lpszClassName = L"ZenoOverlay"; RegisterClassExW(&wc);
    HWND hwnd = CreateWindowExW(WS_EX_LAYERED | WS_EX_TRANSPARENT | WS_EX_TOPMOST | WS_EX_TOOLWINDOW,
        L"ZenoOverlay", L"", WS_POPUP, 0, 0, g_screenW, g_screenH, nullptr, nullptr, wc.hInstance, nullptr);
    SetLayeredWindowAttributes(hwnd, 0, 0, LWA_ALPHA); ShowWindow(hwnd, SW_SHOW); return hwnd;
}

void DrawEsp(Graphics& g) {
    FontFamily ff(L"Consolas"); Font font(&ff, 11, FontStyleRegular, UnitPixel);
    if (S.fovCircle && S.aimbot) {
        float r = S.aimFov.load(); Pen p(ToGdi(S.colFov), 1.2f);
        g.DrawEllipse(&p, g_screenW/2.0f - r, g_screenH/2.0f - r, r*2, r*2);
    }
    { Pen ch(Color(200, 120, 80, 255), 1.5f); float cx = g_screenW/2.0f, cy = g_screenH/2.0f;
      g.DrawLine(&ch, cx-6, cy, cx+6, cy); g.DrawLine(&ch, cx, cy-6, cx, cy+6); }
    std::lock_guard<std::mutex> lock(g_espMutex);
    for (const auto& e : g_espList) {
        if (!e.isEnemy && !S.showTeam) continue;
        Color col = S.teamColors ? (e.isEnemy ? ToGdi(S.colEnemy) : ToGdi(S.colAlly)) : ToGdi(S.colNeutral);
        if (e.isLocked) col = ToGdi(S.colLock);
        float boxH = e.foot.y - e.head.y; if (boxH <= 0 || boxH > 2000) continue;
        float boxW = boxH * 0.5f, leftX = e.head.x - boxW/2, topY = e.head.y;
        Pen box(col, 1.5f); g.DrawRectangle(&box, leftX, topY, boxW, boxH);
        if (S.healthBar) {
            float pct = std::clamp(e.health / 100.0f, 0.0f, 1.0f);
            SolidBrush bg(Color(180, 20, 20, 20)), fg(Color(255, (int)(255*(1-pct)), (int)(255*pct), 30));
            g.FillRectangle(&bg, leftX-6, topY, 3.0f, boxH); g.FillRectangle(&fg, leftX-6, topY + boxH*(1-pct), 3.0f, boxH*pct);
        }
        if (S.skeleton) {
            Pen sk(ToGdi(S.colSkeleton), 1.0f);
            g.DrawLine(&sk, e.head.x, e.head.y, e.head.x, e.head.y + boxH*0.25f);
            g.DrawLine(&sk, e.head.x, e.head.y + boxH*0.25f, e.root.x, e.root.y);
        }
        if (S.tracers) { Pen tr(ToGdi(S.colTracer), 1.0f); g.DrawLine(&tr, g_screenW/2.0f, (float)g_screenH, e.root.x, e.root.y); }
        std::wstring label;
        if (S.distance) { wchar_t buf[32]; swprintf_s(buf, L" %.0fm", e.distance); label += buf; }
        if (!label.empty()) { RectF r(leftX, topY - 16, boxW + 80, 14); SolidBrush txt(col); g.DrawString(label.c_str(), -1, &font, r, nullptr, &txt); }
    }
}

void RenderThread() {
    GdiplusStartupInput gdiIn; ULONG_PTR token = 0; GdiplusStartup(&token, &gdiIn, nullptr);
    HDC screenDC = GetDC(nullptr), memDC = CreateCompatibleDC(screenDC);
    while (g_running) {
        int w = g_screenW, h = g_screenH;
        HBITMAP bmp = CreateCompatibleBitmap(screenDC, w, h), oldBmp = (HBITMAP)SelectObject(memDC, bmp);
        Graphics g(memDC); g.SetSmoothingMode(SmoothingModeAntiAlias); g.SetTextRenderingHint(TextRenderingHintAntiAlias); g.Clear(Color(0, 0, 0, 0));
        if (S.esp) DrawEsp(g);
        BLENDFUNCTION bf{ AC_SRC_OVER, 0, 255, AC_SRC_ALPHA }; POINT pt{0,0}, src{0,0}; SIZE sz{w,h};
        UpdateLayeredWindow(g_overlay, screenDC, &pt, &sz, memDC, &src, 0, &bf, ULW_ALPHA);
        SelectObject(memDC, oldBmp); DeleteObject(bmp); std::this_thread::sleep_for(std::chrono::milliseconds(16));
    }
    DeleteDC(memDC); ReleaseDC(nullptr, screenDC); GdiplusShutdown(token);
}

static int KeyPressedEdge(int vk) {
    static std::map<int, bool> prev;
    bool down = (GetAsyncKeyState(vk) & 0x8000) != 0;
    bool was = prev[vk]; prev[vk] = down; return down && !was;
}

void LogicThread(DWORD pid, uintptr_t base) {
    HANDLE proc = OpenProcess(PROCESS_VM_READ | PROCESS_QUERY_INFORMATION, FALSE, pid);
    if (!proc) { std::cout << "[-] OpenProcess failed.\n"; g_running = false; return; }
    auto ReadPtr = [&](uintptr_t addr) { return ReadMem<uintptr_t>(proc, addr); };

    while (g_running) {
        if (KeyPressedEdge(S.vkQuit)) { g_running = false; break; }
        if (KeyPressedEdge(S.vkAimbot)) S.aimbot = !S.aimbot;
        if (KeyPressedEdge(S.vkEsp)) S.esp = !S.esp;
        if (KeyPressedEdge(S.vkTracers)) S.tracers = !S.tracers;
        if (KeyPressedEdge(S.vkFov)) S.fovCircle = !S.fovCircle;
        if (KeyPressedEdge(S.vkTeam)) S.teamColors = !S.teamColors;
        if (KeyPressedEdge(S.vkLowHp)) S.priorityLowHp = !S.priorityLowHp;
        if (KeyPressedEdge(S.vkMenu)) { HWND h = g_menu; if (h) { BOOL vis = IsWindowVisible(h); ShowWindow(h, vis ? SW_HIDE : SW_SHOW); if (!vis) SetForegroundWindow(h); } }

        if (!g_viewMatrix || !g_entityList) { std::this_thread::sleep_for(std::chrono::milliseconds(200)); continue; }

        uintptr_t fakeDataModel = ReadPtr(base + g_entityList);
        if (!fakeDataModel) { std::this_thread::sleep_for(std::chrono::milliseconds(100)); continue; }
        uintptr_t dataModel = ReadPtr(fakeDataModel + 0x1C0);
        if (!dataModel) { std::this_thread::sleep_for(std::chrono::milliseconds(100)); continue; }
        uintptr_t workspace = ReadPtr(dataModel + 0x178);
        if (!workspace) { std::this_thread::sleep_for(std::chrono::milliseconds(100)); continue; }
        
        uintptr_t childrenStart = ReadPtr(workspace + 0x50);
        uintptr_t childrenEnd   = ReadPtr(workspace + 0x58);

        if (!childrenStart || !childrenEnd) { std::this_thread::sleep_for(std::chrono::milliseconds(100)); continue; }

        int sw = g_screenW, sh = g_screenH; Vector2 crosshair{ sw/2.0f, sh/2.0f };
        std::vector<EspEntity> list; list.reserve(32); EspEntity best{}; float bestScore = 1e9f; bool hasBest = false;
        Matrix4x4 vm = ReadMem<Matrix4x4>(proc, base + g_viewMatrix);

        int count = (int)((childrenEnd - childrenStart) / sizeof(uintptr_t));
        if (count > 150) count = 150;

        for (int i = 0; i < count; ++i) {
            uintptr_t entity = ReadPtr(childrenStart + (i * 8));
            if (!entity) continue;
            uintptr_t rootPart = ReadPtr(entity + g_headBone); 
            if (!rootPart) continue;
            Vector3 pos = ReadMem<Vector3>(proc, rootPart + 0x140);
            if (pos.x == 0 && pos.y == 0 && pos.z == 0) continue;
            Vector2 sHead;
            if (!WorldToScreen(pos, sHead, vm, sw, sh)) continue;

            uintptr_t humanoid = ReadPtr(entity + 0x1B0);
            float hp = humanoid ? ReadMem<float>(proc, humanoid + g_health) : 100.0f;
            bool isEnemy = true; 
            
            EspEntity e{};
            e.head = { sHead.x, sHead.y - 20 };
            e.root = sHead;
            e.foot = { sHead.x, sHead.y + 40 };
            e.worldPos = pos; e.health = hp; e.distance = 10.0f; e.isEnemy = isEnemy; e.isLocked = false;

            float d2 = Distance2D(sHead, crosshair);
            float score = S.priorityLowHp ? (hp + d2 * 0.1f) : d2;
            if (isEnemy && score < bestScore && d2 < S.aimFov.load()) { bestScore = score; best = e; hasBest = true; }
            list.push_back(std::move(e));
        }

        if (hasBest) { for (auto& e : list) { if (std::fabs(e.head.x - best.head.x) < 0.5f && std::fabs(e.head.y - best.head.y) < 0.5f) { e.isLocked = true; break; } } }
        { std::lock_guard<std::mutex> lock(g_espMutex); g_espList = std::move(list); }

        if (S.aimbot && (GetAsyncKeyState(S.vkAimHold.load()) & 0x8000) && hasBest) {
            float dx = best.root.x - crosshair.x;
            float dy = best.root.y - crosshair.y;
            float smooth = std::max(1.0f, S.aimSmooth.load()); MoveMouse(dx / smooth, dy / smooth);
        }
        std::this_thread::sleep_for(std::chrono::milliseconds(5));
    }
    CloseHandle(proc);
}

enum : int {
    ID_CHK_AIM = 100, ID_CHK_ESP, ID_CHK_TRACER, ID_CHK_DIST, ID_CHK_TEAMCOL, ID_CHK_SHOWTEAM,
    ID_CHK_LOWHP, ID_CHK_FOV, ID_CHK_SKEL, ID_CHK_HP, ID_CHK_NAME, ID_CHK_WPN,
    ID_SLD_FOV, ID_SLD_SMOOTH, ID_SLD_PRED, ID_BONE_HEAD, ID_BONE_ROOT, ID_BONE_FOOT,
    ID_COL_ENEMY, ID_COL_ALLY, ID_COL_NEUTRAL, ID_COL_LOCK, ID_COL_TRACER, ID_COL_SKEL, ID_COL_FOV,
    ID_LBL_FOV, ID_LBL_SMOOTH, ID_LBL_PRED,
    ID_HK_AIM, ID_HK_ESP, ID_HK_TRACER, ID_HK_FOV, ID_HK_TEAM, ID_HK_LOWHP, ID_HK_MENU, ID_HK_QUIT, ID_HK_AIMHOLD,
    ID_BTN_SAVE, ID_BTN_LOAD, ID_BTN_DEFAULT
};

struct HkButton { HWND hwnd; int* target; };
static std::vector<HkButton> g_hkButtons;
static HWND g_hkActive = nullptr;

std::wstring KeyName(int vk) {
    if (vk == 0) return L"(none)";
    if (vk == VK_RBUTTON) return L"RMB"; if (vk == VK_LBUTTON) return L"LMB";
    if (vk >= VK_F1 && vk <= VK_F24) { wchar_t b[8]; swprintf_s(b, L"F%d", vk - VK_F1 + 1); return b; }
    if (vk >= 'A' && vk <= 'Z') return std::wstring(1, (wchar_t)vk);
    if (vk >= '0' && vk <= '9') return std::wstring(1, (wchar_t)vk);
    if (vk == VK_INSERT) return L"Insert"; if (vk == VK_END) return L"End";
    return L"VK" + std::to_wstring(vk);
}

void SyncControlsFromSettings(HWND hwnd) {
    auto setChk = [&](int id, std::atomic<bool>& v) { SendDlgItemMessageW(hwnd, id, BM_SETCHECK, v.load() ? BST_CHECKED : BST_UNCHECKED, 0); };
    setChk(ID_CHK_AIM, S.aimbot); setChk(ID_CHK_ESP, S.esp); setChk(ID_CHK_TRACER, S.tracers);
    setChk(ID_CHK_DIST, S.distance); setChk(ID_CHK_TEAMCOL, S.teamColors); setChk(ID_CHK_SHOWTEAM, S.showTeam);
    setChk(ID_CHK_LOWHP, S.priorityLowHp); setChk(ID_CHK_FOV, S.fovCircle); setChk(ID_CHK_SKEL, S.skeleton);
    setChk(ID_CHK_HP, S.healthBar); setChk(ID_CHK_NAME, S.nameEsp); setChk(ID_CHK_WPN, S.weaponEsp);
    SendDlgItemMessageW(hwnd, ID_SLD_FOV, TBM_SETPOS, TRUE, (LPARAM)S.aimFov.load());
    SendDlgItemMessageW(hwnd, ID_SLD_SMOOTH, TBM_SETPOS, TRUE, (LPARAM)(S.aimSmooth.load() * 10));
    wchar_t buf[64]; swprintf_s(buf, L"FOV: %.0f", S.aimFov.load()); SetDlgItemTextW(hwnd, ID_LBL_FOV, buf);
    swprintf_s(buf, L"Smooth: %.1f", S.aimSmooth.load()); SetDlgItemTextW(hwnd, ID_LBL_SMOOTH, buf);
    for (auto& hk : g_hkButtons) { if (hk.hwnd) SetWindowTextW(hk.hwnd, KeyName(*hk.target).c_str()); }
}

HWND MakeCheck(HWND p, const wchar_t* t, int id, int x, int y) { return CreateWindowExW(0, L"BUTTON", t, WS_CHILD|WS_VISIBLE|BS_AUTOCHECKBOX, x, y, 140, 20, p, (HMENU)(INT_PTR)id, nullptr, nullptr); }
HWND MakeLabel(HWND p, const wchar_t* t, int x, int y, int w, int h, int id = -1) { return CreateWindowExW(0, L"STATIC", t, WS_CHILD|WS_VISIBLE, x, y, w, h, p, (HMENU)(INT_PTR)id, nullptr, nullptr); }
HWND MakeSlider(HWND p, int id, int x, int y, int w, int minv, int maxv) { HWND h = CreateWindowExW(0, TRACKBAR_CLASSW, L"", WS_CHILD|WS_VISIBLE|TBS_HORZ|TBS_NOTICKS, x, y, w, 24, p, (HMENU)(INT_PTR)id, nullptr, nullptr); SendMessageW(h, TBM_SETRANGE, TRUE, MAKELONG(minv, maxv)); return h; }
HWND MakeColorBtn(HWND p, int id, int x, int y) { return CreateWindowExW(0, L"BUTTON", L"", WS_CHILD|WS_VISIBLE|BS_OWNERDRAW, x, y, 60, 22, p, (HMENU)(INT_PTR)id, nullptr, nullptr); }
HWND MakeHkBtn(HWND p, int id, int x, int y) { return CreateWindowExW(0, L"BUTTON", L"", WS_CHILD|WS_VISIBLE|BS_PUSHBUTTON, x, y, 90, 22, p, (HMENU)(INT_PTR)id, nullptr, nullptr); }

LRESULT CALLBACK MenuProc(HWND hwnd, UINT msg, WPARAM wParam, LPARAM lParam) {
    switch (msg) {
    case WM_CREATE: {
        int y = 10;
        MakeLabel(hwnd, L"--- Toggles ---", 10, y, 300, 18); y += 22;
        MakeCheck(hwnd, L"Aimbot", ID_CHK_AIM, 10, y); MakeCheck(hwnd, L"ESP", ID_CHK_ESP, 160, y); y += 24;
        MakeCheck(hwnd, L"Tracers", ID_CHK_TRACER, 10, y); MakeCheck(hwnd, L"Distance", ID_CHK_DIST, 160, y); y += 24;
        MakeCheck(hwnd, L"Team Colors", ID_CHK_TEAMCOL, 10, y); MakeCheck(hwnd, L"Show Teammates", ID_CHK_SHOWTEAM, 160, y); y += 24;
        MakeCheck(hwnd, L"Low-HP Priority", ID_CHK_LOWHP, 10, y); MakeCheck(hwnd, L"FOV Circle", ID_CHK_FOV, 160, y); y += 24;
        MakeCheck(hwnd, L"Skeleton", ID_CHK_SKEL, 10, y); MakeCheck(hwnd, L"Health Bar", ID_CHK_HP, 160, y); y += 24;
        MakeCheck(hwnd, L"Name", ID_CHK_NAME, 10, y); MakeCheck(hwnd, L"Weapon", ID_CHK_WPN, 160, y); y += 30;

        MakeLabel(hwnd, L"--- Aimbot ---", 10, y, 300, 18); y += 22;
        MakeLabel(hwnd, L"FOV", 10, y+4, 60, 18, ID_LBL_FOV); MakeSlider(hwnd, ID_SLD_FOV, 10, y+22, 320, 20, 800); y += 52;
        MakeLabel(hwnd, L"Smooth", 10, y+4, 60, 18, ID_LBL_SMOOTH); MakeSlider(hwnd, ID_SLD_SMOOTH, 10, y+22, 320, 10, 100); y += 52;
        MakeLabel(hwnd, L"Target bone:", 10, y, 100, 18);
        CreateWindowExW(0, L"BUTTON", L"Head", WS_CHILD|WS_VISIBLE|BS_AUTORADIOBUTTON|WS_GROUP, 110, y, 60, 22, hwnd, (HMENU)ID_BONE_HEAD, nullptr, nullptr);
        CreateWindowExW(0, L"BUTTON", L"Root", WS_CHILD|WS_VISIBLE|BS_AUTORADIOBUTTON, 175, y, 60, 22, hwnd, (HMENU)ID_BONE_ROOT, nullptr, nullptr);
        CreateWindowExW(0, L"BUTTON", L"Foot", WS_CHILD|WS_VISIBLE|BS_AUTORADIOBUTTON, 240, y, 60, 22, hwnd, (HMENU)ID_BONE_FOOT, nullptr, nullptr);
        y += 34;

        MakeLabel(hwnd, L"--- Colors ---", 10, y, 300, 18); y += 22;
        MakeLabel(hwnd, L"Enemy", 10, y+4, 70, 18); MakeColorBtn(hwnd, ID_COL_ENEMY, 90, y);
        MakeLabel(hwnd, L"Ally", 170, y+4, 50, 18); MakeColorBtn(hwnd, ID_COL_ALLY, 230, y); y += 26;
        MakeLabel(hwnd, L"Neutral", 10, y+4, 70, 18); MakeColorBtn(hwnd, ID_COL_NEUTRAL, 90, y);
        MakeLabel(hwnd, L"Lock", 170, y+4, 50, 18); MakeColorBtn(hwnd, ID_COL_LOCK, 230, y); y += 26;
        MakeLabel(hwnd, L"Tracer", 10, y+4, 70, 18); MakeColorBtn(hwnd, ID_COL_TRACER, 90, y);
        MakeLabel(hwnd, L"Skeleton", 170, y+4, 50, 18); MakeColorBtn(hwnd, ID_COL_SKEL, 230, y); y += 26;
        MakeLabel(hwnd, L"FOV", 10, y+4, 70, 18); MakeColorBtn(hwnd, ID_COL_FOV, 90, y); y += 30;

        MakeLabel(hwnd, L"--- Hotkeys (click, then press a key) ---", 10, y, 360, 18); y += 22;
        auto mkHk = [&](const wchar_t* name, int btnId, int* target, int x, int yy) {
            MakeLabel(hwnd, name, x, yy+4, 90, 18); HWND b = MakeHkBtn(hwnd, btnId, x + 90, yy); g_hkButtons.push_back({ b, target });
        };
        mkHk(L"Aimbot:", ID_HK_AIM, (int*)&S.vkAimbot, 10, y); mkHk(L"ESP:", ID_HK_ESP, (int*)&S.vkEsp, 220, y); y += 26;
        mkHk(L"Tracers:", ID_HK_TRACER, (int*)&S.vkTracers, 10, y); mkHk(L"FOV Circle:", ID_HK_FOV, (int*)&S.vkFov, 220, y); y += 26;
        mkHk(L"Team Color:", ID_HK_TEAM, (int*)&S.vkTeam, 10, y); mkHk(L"Low-HP:", ID_HK_LOWHP, (int*)&S.vkLowHp, 220, y); y += 26;
        mkHk(L"Menu:", ID_HK_MENU, (int*)&S.vkMenu, 10, y); mkHk(L"Quit:", ID_HK_QUIT, (int*)&S.vkQuit, 220, y); y += 26;
        mkHk(L"Aim Hold:", ID_HK_AIMHOLD, (int*)&S.vkAimHold, 10, y); y += 30;

        CreateWindowExW(0, L"BUTTON", L"Defaults", WS_CHILD|WS_VISIBLE|BS_PUSHBUTTON, 10, y, 100, 26, hwnd, (HMENU)ID_BTN_DEFAULT, nullptr, nullptr);
        SyncControlsFromSettings(hwnd); return 0;
    }
    case WM_HSCROLL: {
        HWND sl = (HWND)lParam; int id = GetDlgCtrlID(sl); int pos = (int)SendMessageW(sl, TBM_GETPOS, 0, 0);
        wchar_t buf[64];
        if (id == ID_SLD_FOV) { S.aimFov = (float)pos; swprintf_s(buf, L"FOV: %d", pos); SetDlgItemTextW(hwnd, ID_LBL_FOV, buf); }
        else if (id == ID_SLD_SMOOTH) { float v = pos / 10.0f; S.aimSmooth = v; swprintf_s(buf, L"Smooth: %.1f", v); SetDlgItemTextW(hwnd, ID_LBL_SMOOTH, buf); }
        return 0;
    }
    case WM_COMMAND: {
        int id = LOWORD(wParam); int code = HIWORD(wParam);
        if (code == BN_CLICKED) {
            auto chk = [&](int cid, std::atomic<bool>& v) { if (id == cid) v = (SendDlgItemMessageW(hwnd, cid, BM_GETCHECK, 0, 0) == BST_CHECKED); };
            chk(ID_CHK_AIM, S.aimbot); chk(ID_CHK_ESP, S.esp); chk(ID_CHK_TRACER, S.tracers); chk(ID_CHK_DIST, S.distance);
            chk(ID_CHK_TEAMCOL, S.teamColors); chk(ID_CHK_SHOWTEAM, S.showTeam); chk(ID_CHK_LOWHP, S.priorityLowHp);
            chk(ID_CHK_FOV, S.fovCircle); chk(ID_CHK_SKEL, S.skeleton); chk(ID_CHK_HP, S.healthBar);
            chk(ID_CHK_NAME, S.nameEsp); chk(ID_CHK_WPN, S.weaponEsp);
            if (id == ID_BONE_HEAD) S.boneTarget = 0; if (id == ID_BONE_ROOT) S.boneTarget = 1; if (id == ID_BONE_FOOT) S.boneTarget = 2;

            auto pickColor = [&](int cid, std::atomic<COLORREF>& target) {
                if (id != cid) return; static COLORREF cust[16]{}; CHOOSECOLORW cc{ sizeof(cc) };
                cc.hwndOwner = hwnd; cc.rgbResult = target.load(); cc.lpCustColors = cust; cc.Flags = CC_FULLOPEN | CC_RGBINIT;
                if (ChooseColorW(&cc)) { target = cc.rgbResult; InvalidateRect(GetDlgItem(hwnd, cid), nullptr, TRUE); }
            };
            pickColor(ID_COL_ENEMY, S.colEnemy); pickColor(ID_COL_ALLY, S.colAlly); pickColor(ID_COL_NEUTRAL, S.colNeutral);
            pickColor(ID_COL_LOCK, S.colLock); pickColor(ID_COL_TRACER, S.colTracer); pickColor(ID_COL_SKEL, S.colSkeleton); pickColor(ID_COL_FOV, S.colFov);

            auto bind = [&](int cid) {
                if (id != cid) return;
                for (auto& hk : g_hkButtons) { if (GetDlgCtrlID(hk.hwnd) == cid) { g_hkActive = hk.hwnd; SetWindowTextW(hk.hwnd, L"...press key..."); break; } }
            };
            bind(ID_HK_AIM); bind(ID_HK_ESP); bind(ID_HK_TRACER); bind(ID_HK_FOV); bind(ID_HK_TEAM); bind(ID_HK_LOWHP); bind(ID_HK_MENU); bind(ID_HK_QUIT); bind(ID_HK_AIMHOLD);

            if (id == ID_BTN_DEFAULT) {
                S.aimbot = true; S.esp = true; S.tracers = false; S.distance = true; S.teamColors = true; S.showTeam = false;
                S.priorityLowHp = false; S.fovCircle = true; S.skeleton = true; S.healthBar = true; S.nameEsp = true; S.weaponEsp = true;
                S.aimFov = 300; S.aimSmooth = 2; S.colEnemy = RGB(255,60,60); S.colAlly = RGB(60,200,60); S.colNeutral = RGB(220,220,220);
                S.colLock = RGB(120,80,255); S.colTracer = RGB(255,80,120); S.colSkeleton = RGB(255,255,255); S.colFov = RGB(120,80,255);
                S.vkAimbot = VK_F1; S.vkEsp = VK_F2; S.vkTracers = VK_F3; S.vkFov = VK_F4; S.vkTeam = VK_F5; S.vkLowHp = VK_F6;
                S.vkMenu = VK_INSERT; S.vkQuit = VK_END; S.vkAimHold = VK_RBUTTON;
                SyncControlsFromSettings(hwnd);
                for (int c : {ID_COL_ENEMY, ID_COL_ALLY, ID_COL_NEUTRAL, ID_COL_LOCK, ID_COL_TRACER, ID_COL_SKEL, ID_COL_FOV}) InvalidateRect(GetDlgItem(hwnd, c), nullptr, TRUE);
            }
        }
        return 0;
    }
    case WM_KEYDOWN: {
        if (g_hkActive) {
            for (auto& hk : g_hkButtons) { if (hk.hwnd == g_hkActive) { *hk.target = (int)wParam; SetWindowTextW(hk.hwnd, KeyName((int)wParam).c_str()); break; } }
            g_hkActive = nullptr; return 0;
        }
        return 0;
    }
    case WM_DRAWITEM: {
        LPDRAWITEMSTRUCT dis = (LPDRAWITEMSTRUCT)lParam; int id = (int)dis->CtlID; COLORREF c = RGB(0,0,0);
        switch (id) {
        case ID_COL_ENEMY: c = S.colEnemy; break; case ID_COL_ALLY: c = S.colAlly; break;
        case ID_COL_NEUTRAL: c = S.colNeutral; break; case ID_COL_LOCK: c = S.colLock; break;
        case ID_COL_TRACER: c = S.colTracer; break; case ID_COL_SKEL: c = S.colSkeleton; break;
        case ID_COL_FOV: c = S.colFov; break; default: return 0;
        }
        HBRUSH br = CreateSolidBrush(c); FillRect(dis->hDC, &dis->rcItem, br); DeleteObject(br);
        FrameRect(dis->hDC, &dis->rcItem, (HBRUSH)GetStockObject(BLACK_BRUSH)); return TRUE;
    }
    case WM_CLOSE: ShowWindow(hwnd, SW_HIDE); return 0;
    case WM_DESTROY: return 0;
    }
    return DefWindowProcW(hwnd, msg, wParam, lParam);
}

HWND CreateMenuWindow() {
    WNDCLASSEXW wc{ sizeof(wc) }; wc.lpfnWndProc = MenuProc; wc.hInstance = GetModuleHandle(nullptr);
    wc.lpszClassName = L"ZenoMenu"; wc.hbrBackground = (HBRUSH)(COLOR_WINDOW + 1); wc.hCursor = LoadCursor(nullptr, IDC_ARROW);
    RegisterClassExW(&wc);
    HWND hwnd = CreateWindowExW(0, L"ZenoMenu", L"ZenoAim — Settings", WS_OVERLAPPEDWINDOW & ~WS_MAXIMIZEBOX & ~WS_THICKFRAME,
        100, 100, 420, 820, nullptr, nullptr, wc.hInstance, nullptr);
    ShowWindow(hwnd, SW_SHOW); return hwnd;
}

int WINAPI wWinMain(HINSTANCE, HINSTANCE, PWSTR, int) {
    AllocConsole(); FILE* f; freopen_s(&f, "CONOUT$", "w", stdout); SetConsoleOutputCP(CP_UTF8);
    SetConsoleTitleW(L"ZenoAim - Debug Console");
    std::cout << "[Zeno] Integrated Edition\n";

    INITCOMMONCONTROLSEX icc{ sizeof(icc), ICC_BAR_CLASSES | ICC_STANDARD_CLASSES };
    InitCommonControlsEx(&icc);

    std::cout << "[Zeno] Waiting for Roblox...\n";
    DWORD pid = 0;
    while (!(pid = GetProcessId(L"RobloxPlayerBeta.exe"))) {
        std::this_thread::sleep_for(std::chrono::seconds(1));
    }

    std::cout << "[Zeno] Found Roblox! PID=" << pid << "\n";
    size_t modSize = 0;
    uintptr_t base = GetModuleBase(pid, L"RobloxPlayerBeta.exe", modSize);
    std::cout << "[Zeno] base=0x" << std::hex << base << std::dec << "\n";

    HANDLE hProc = OpenProcess(PROCESS_VM_READ | PROCESS_QUERY_INFORMATION, FALSE, pid);
    if (!hProc) {
        std::cout << "[-] OpenProcess failed! Error: " << GetLastError() << "\n";
        std::cout << "[-] MUST RUN AS ADMINISTRATOR!\n";
        system("pause"); return 1;
    }

    if (hProc) { AutoResolveOffsets(hProc, base, modSize); CloseHandle(hProc); }

    // VisualEngine을 못 찾아도 프로그램이 죽지 않게 수정
    if (!g_entityList) {
        std::cout << "[-] Critical failure: FakeDataModel not found.\n"; 
        system("pause"); return 1;
    }
    
    if (!g_viewMatrix) {
        std::cout << "[!] Warning: VisualEngine not found. ESP will not render.\n";
        std::cout << "[!] Opening menu anyway...\n";
    }

    g_screenW = GetSystemMetrics(SM_CXSCREEN);
    g_screenH = GetSystemMetrics(SM_CYSCREEN);

    g_overlay = CreateOverlay();
    g_menu = CreateMenuWindow();
    SyncControlsFromSettings(g_menu);

    std::cout << "[Zeno] Overlay created. Menu is visible.\n";
    std::cout << "[Zeno] Press INSERT to toggle menu. Press END to quit.\n";

    std::thread tRender(RenderThread);
    std::thread tLogic(LogicThread, pid, base);

    MSG msg;
    while (g_running && GetMessageW(&msg, nullptr, 0, 0)) {
        TranslateMessage(&msg); DispatchMessageW(&msg);
    }
    g_running = false;
    tRender.join(); tLogic.join();
    if (g_overlay) DestroyWindow(g_overlay); if (g_menu) DestroyWindow(g_menu);
    
    std::cout << "[Zeno] Exited.\n";
    system("pause");
    return 0;
}
