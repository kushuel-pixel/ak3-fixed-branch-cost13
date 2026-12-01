import AK3FactorBridgeCycleCheck
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem checked : checkCycleReceipt 102 [1940, 1941, 1942, 1928, 1929, 1943, 1944, 1945, 1930, 1931, 1946, 1947, 1948, 1949, 1950, 1951, 1952, 1953, 1954, 1955, 1973, 1974, 1975, 1976, 779, 780, 1977, 1978, 1979, 1982, 1980, 1981, 1983, 1984, 1985, 1986, 1987, 1988, 1989] 1985 1989 = true := by decide +kernel
theorem cycleReceipt102 (rev : ReverseAll) : CheckedCycle 102 :=
  checked_cycle rev 102 [1940, 1941, 1942, 1928, 1929, 1943, 1944, 1945, 1930, 1931, 1946, 1947, 1948, 1949, 1950, 1951, 1952, 1953, 1954, 1955, 1973, 1974, 1975, 1976, 779, 780, 1977, 1978, 1979, 1982, 1980, 1981, 1983, 1984, 1985, 1986, 1987, 1988, 1989] 1985 1989 checked
end AK3.FactorBridge
