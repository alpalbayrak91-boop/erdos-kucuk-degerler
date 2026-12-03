// ONERI [Claude, 2026-12-03]: erdos272_bn_fast.cpp (Implementation 1) icin komut satiri surucusu.
// Cozucu kaynagi DEGISTIRILMEDEN dahil edilir (sha256 ayni kalir); yalniz sabit main() yerine (N, T) argumanli main gelir.
#define main erdos272_original_main_unused
#include "erdos272_bn_fast.cpp"
#undef main
int main(int argc, char** argv) {
    if (argc < 3) { cerr << "kullanim: impl1 N T\n"; return 1; }
    int N = atoi(argv[1]), T = atoi(argv[2]);
    auto t0 = chrono::steady_clock::now();
    FastBNSolver s; s.init_graph(N, T);
    bool sat = s.solve();
    double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    if (sat) verify_witness(N, s.witness);
    cout << "IMPL1 ns N=" << N << " T=" << T << " result=" << (sat ? "SAT" : "UNSAT")
         << " nodes=" << s.total_nodes.load() << " wall=" << fixed << setprecision(3) << dt
         << "s threads=" << omp_get_max_threads() << "\n" << flush;
    return 0;
}
