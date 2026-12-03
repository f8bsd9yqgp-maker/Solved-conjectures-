from fractions import Fraction as Q

a = [Q(1)]
for n in range(25):
    a.append((n * a[n] - sum(a[k] * a[n-k] for k in range(n+1))) / (n+1))

assert all(a[n] < 0 for n in range(11, 26))
assert all(a[n] <= a[n-1]/2 for n in range(15, 26))
assert all(0 <= a[2*j] and a[2*j-1] <= -2*a[2*j] for j in range(1, 6))
print("All exact rational seed inequalities checked.")
