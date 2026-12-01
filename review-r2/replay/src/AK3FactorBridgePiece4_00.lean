import AK3FactorBridgeReceiptPieces
import AK3FactorBridgeArchiveSizes
namespace AK3.FactorBridge
set_option maxRecDepth 40000
set_option maxHeartbeats 0
def pieces4_00 : RowPieces :=
  ⟨⟨1945,1948,[1940, 1941, 1942, 1928, 1929, 1943, 1944, 1945],[1930, 1931, 1946, 1947, 1948]⟩,⟨1955,1979,[1949, 1950, 1951, 1952, 1953, 1954, 1955],[1973, 1974, 1975, 1976, 779, 780, 1977, 1978, 1979]⟩,0,[],[1982, 1980, 1981, 1983, 1984, 1985, 1986, 1987, 1988, 1989]⟩
theorem pieces4_00_0 : testA (routeAt 4 0).left pieces4_00.left = true := by decide +kernel
theorem pieces4_00_1 : testB (routeAt 4 0).left pieces4_00.left = true := by decide +kernel
theorem pieces4_00_2 : testA (routeAt 4 0).right pieces4_00.right = true := by decide +kernel
theorem pieces4_00_3 : testB (routeAt 4 0).right pieces4_00.right = true := by decide +kernel
theorem pieces4_00_4 : testPre (routeAt 4 0) pieces4_00 = true := by decide +kernel
private theorem archived_pair : archivedAt 4 0 = (1985, 1989) := by
  have hr : AK3.FactorLower.Shortlist.roots4[0]? = some (72, 76) := by decide +kernel
  simp only [archivedAt, oldCode, hr, Option.getD_some]
  apply Prod.ext
  all_goals
    simp only [oldIdCert4,Array.getElem?_append,Array.size_append,sz_oldIds4_0,sz_oldIds4_1,sz_oldIds4_2,sz_oldIds4_3,sz_oldIds4_4,sz_oldIds4_5,sz_oldIds4_6,sz_oldIds4_7]
    decide +kernel

private theorem core_literal :
    (takeCore (routeAt 4 0) pieces4_00.left.last pieces4_00.right.last pieces4_00.prefixResult pieces4_00.coreReceipt ==
    some ((1985, 1989),[])) = true := by decide +kernel

theorem pieces4_00_5 : testCoreAt 4 0 pieces4_00 = true := by
  simpa only [testCoreAt,archived_pair] using core_literal
theorem proof4_00 (rev : ReverseAll) : idRow lowIds (routeAt 4 0) = archivedAt 4 0 :=
  all_pieces_sound rev 4 0 pieces4_00 pieces4_00_0 pieces4_00_1 pieces4_00_2 pieces4_00_3 pieces4_00_4 pieces4_00_5
#print axioms proof4_00
end AK3.FactorBridge
