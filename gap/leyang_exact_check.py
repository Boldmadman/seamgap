#!/usr/bin/env python3
"""L=6 精确配分函数（转移矩阵 + FFT 取系数）→ 精确零点，用于校验零点管线与单位换算。
Z_Potts(β) = Tr(T^L), T_{a,b} = exp(β [V(a,b) + (H(a)+H(b))/2]), β = 1.5 K。
"""
import numpy as np, itertools, time

def exact_energy_dist(L):
    states = np.array(list(itertools.product(range(3), repeat=L)), dtype=np.int8)  # (3^L, L)
    S = len(states)
    # H(a) = 水平键等值数
    H = (states == np.roll(states, -1, axis=1)).sum(axis=1).astype(np.float64)
    # V(a,b) = 垂直键等值数
    V = (states[:, None, :] == states[None, :, :]).sum(axis=2).astype(np.float64)
    M = 2 * L * L + 1
    ks = np.arange(M)
    xs = np.exp(2j * np.pi * ks / M)
    Zs = np.empty(M, dtype=complex)
    t0 = time.time()
    for idx, x in enumerate(xs):
        beta = np.log(x)
        T = np.exp(beta * (V + 0.5 * (H[:, None] + H[None, :])))
        w = np.linalg.eigvals(T)
        Zs[idx] = np.sum(w ** L)
    nE = np.real(np.fft.ifft(Zs) * M)  # 若 Zs[k]=sum_E nE e^{2πi k E/M}，ifft 给出 nE（乘 M 还原）
    # np.fft.ifft(Zs)[E] = (1/M) sum_k Zs[k] e^{+2πi k E/M}；而 Zs[k]=sum_E nE e^{2πikE/M} → 需要反号
    nE2 = np.real(np.fft.fft(Zs) / M)  # fft: sum_k Zs[k] e^{-2πi k E/M} → = M nE
    print(f"L={L} states={S} time={time.time()-t0:.1f}s")
    # 检查一致性：能量分布应非负、总数为 3^{L^2}
    print("nE(ifft) 负值个数:", int((nE < -1e-6).sum()), " nE(fft)/M 负值个数:", int((nE2 < -1e-6).sum()))
    tot1 = nE.sum(); tot2 = nE2.sum()
    print(f"sum nE(ifft)={tot1:.6e}  sum nE(fft)/M={tot2:.6e}  3^(L^2)={3**(L*L):.6e}")
    nE = nE2
    return nE

def zeros_of_coeffs(nE, beta0, tol=1e-10):
    coef = nE.copy()
    coef[np.abs(coef) < 1e-7 * np.abs(coef).max()] = 0.0
    # 找非零范围
    nz = np.nonzero(np.abs(coef) > 0)[0]
    c = coef[nz[0]:nz[-1] + 1]
    roots = np.roots(c[::-1])
    roots = roots[np.abs(roots) > 0]
    betas = np.log(roots.astype(complex))
    # 取 Im>0 且 |Re| 小的分支
    out = []
    for b in betas:
        for k in (-2, -1, 0, 1, 2):
            bb = b + 2j * np.pi * k
            if bb.imag > 1e-8 and abs(bb.real - beta0) < 1.0:
                out.append(bb)
    out.sort(key=lambda z: z.imag)
    return np.array(out)

if __name__ == "__main__":
    L = 6
    nE = exact_energy_dist(L)
    beta0 = np.log(1 + np.sqrt(3))
    print(f"beta_c={beta0:.6f}, K_c={beta0*2/3:.6f}")
    zs = zeros_of_coeffs(nE, beta0)
    print("精确零点（β 平面，前 8 个）：")
    for z in zs[:8]:
        d = z - beta0
        print(f"  β={z.real:.6f}{z.imag:+.6f}i  δβ={d.real:+.6f}{d.imag:+.6f}i  K={(2/3)*z.real:.6f}{(2/3)*z.imag:+.6f}i  δ*L^1.2={d*L**1.2:.4f}")
    np.save("leyang_exact_L6_nE.npy", nE)
