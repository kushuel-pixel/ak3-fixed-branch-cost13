import Mathlib.Tactic

namespace AK3.FactorBridge
variable {F G : Type*} [Group F] [Group G]

def shiftCompare (s : F →* F) (e d : F) : F := e * s d * e⁻¹ * d⁻¹

/-- The only operations needed to express the read of the unknown difference. -/
def unfoldRead (s : F →* F) (e a : F) (f : F →* G) : Nat → G
  | 0 => 1
  | n+1 => (f a)⁻¹ * (f e * unfoldRead s e a (f.comp s) n * (f e)⁻¹)

theorem unfoldRead_sound (s : F →* F) (e d : F) :
    ∀ (n : Nat) (f : F →* G), f (s^[n] d) = 1 →
       f d = unfoldRead s e (shiftCompare s e d) f n := by
  intro n
  induction n with
  | zero => intro f h; exact h
  | succ n ih =>
    intro f h
    have h' : (f.comp s) (s^[n] d) = 1 := by
      rw [Function.iterate_succ_apply'] at h
      exact h
    have hh := ih (f.comp s) h'
    simp only [unfoldRead]
    rw [← hh]
    simp only [shiftCompare,map_mul,map_inv]
    change f d = (f e * f (s d) * (f e)⁻¹ * (f d)⁻¹)⁻¹ *
       (f e * f (s d) * (f e)⁻¹)
    group

/-- The ordered factors used by the existing finite-plan compiler. -/
def expandedFactors (s : F →* F) (e a : F) (f : F →* G) (g : G) : Nat → G
  | 0 => 1
  | n+1 => (g * (f a)⁻¹ * g⁻¹) * expandedFactors s e a (f.comp s) (g * f e) n

theorem expanded_eq (s : F →* F) (e a : F) (f : F →* G) (g : G) (n : Nat) :
    expandedFactors s e a f g n = g * unfoldRead s e a f n * g⁻¹ := by
  induction n generalizing f g with
  | zero => simp [expandedFactors,unfoldRead]
  | succ n ih =>
    simp only [expandedFactors,unfoldRead,ih]
    group

/-- If a read cannot distinguish the real and truncated shifts, the read
of the unknown comparison is determined by the original target. -/
theorem safe_read (s p : F →* F) (e d q : F) (f : F →* G)
    (hs : f.comp p = f.comp s) (orig : shiftCompare p e d = q) :
    f (shiftCompare s e d) = f q := by
  have h := DFunLike.congr_fun hs d
  change f (p d) = f (s d) at h
  rw [← orig]
  simp only [shiftCompare,map_mul,map_inv,h]

/-- The form used at a known-only low read. -/
theorem low_row (r baseReal baseTrunc x q : G)
    (eq : r * baseReal * r⁻¹ * (x⁻¹ * baseTrunc)⁻¹ = q) :
    x = (r * baseReal * r⁻¹ * baseTrunc⁻¹)⁻¹ * q := by
  rw [← eq]
  group

/-- The form used at a cycle phase with one unknown occurrence in each
expansion. The four known parts, and the accumulated edge, may be arbitrary. -/
theorem phase_row (r pre g post tail x y q : G)
    (eq : r * (pre * (g * y⁻¹ * g⁻¹) * post) * r⁻¹ * (x⁻¹ * tail)⁻¹ = q) :
    let base := r * (pre * post) * r⁻¹ * tail⁻¹
    let left := base⁻¹ * (r * pre * g)
    x = left * y * (left⁻¹ * base⁻¹ * q) := by
  dsimp
  rw [← eq]
  group

#print axioms unfoldRead_sound
#print axioms expanded_eq
#print axioms safe_read
#print axioms phase_row
end AK3.FactorBridge
