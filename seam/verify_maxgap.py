from fractions import Fraction
import sys

def Rn(beta, m, n):
    # integers r in [0, m*(beta^n-1)/(beta-1)] representable as sum a_i beta^{n-i}
    R = {0}
    for _ in range(n):
        R = {beta*r + a for r in R for a in range(m+1)}
    return R

def maxgap_int(beta, m, n):
    R = sorted(Rn(beta, m, n))
    return max(R[i+1]-R[i] for i in range(len(R)-1)) if len(R) > 1 else 0

def Tnum(n, beta, m):
    # T_n = m*(beta^n-1)/((beta-1)*beta^n); as gap numerator over beta^n scale:
    # predicted maxgap = (1 - T_{n-1})/beta = ((beta-1)*beta^{n-1} - m*(beta^{n-1}-1)) / ((beta-1)*beta^{n})
    if n == 0:
        return 1  # (1-0)/beta = 1/beta -> numerator 1 over beta^1... handle separately
    num = (beta-1)*beta**(n-1) - m*(beta**(n-1)-1)
    return num  # maxgap = num / ((beta-1)*beta^n)

fails = checks = 0
for beta in [2,3,4,5]:
    for m in range(1, beta-1):  # m=0 单点退化（S_n={0}，无连续对），按预注册 C1「连续对存在」量词豁免
        for n in range(1, 9):
            mg = maxgap_int(beta, m, n)  # integer over beta^n
            pred = Tnum(n, beta, m)      # numerator over (beta-1)*beta^n -> scale
            # compare mg/beta^n == pred/((beta-1)*beta^n)  <=>  mg*(beta-1) == pred
            checks += 1
            if mg*(beta-1) != pred:
                fails += 1
                print(f"FAIL beta={beta} m={m} n={n}: maxgap={mg}/beta^{n} pred={pred}/((beta-1)beta^{n})")
print(f"checks={checks} fails={fails}")
print("limit law: maxgap_n8 vs (beta-1-m)/(beta(beta-1))")
for beta in [2,3,4,5]:
    for m in range(1, beta-1):
        lim = Fraction(beta-1-m, beta*(beta-1))
        mg8 = Fraction(maxgap_int(beta, m, 8), beta**8)
        print(f"beta={beta} m={m}: limit={float(lim):.8f} maxgap_n8={float(mg8):.8f} gap_to_limit={float(mg8-lim):.2e}")
