import AK3TwistDescent
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Functor.OfSequence

namespace AK3.LabelReplay.Grounding.EndoLimit
open CategoryTheory Limits GrpCat.FilteredColimits
noncomputable section

variable {G : Type} [Group G] (f : G →* G)

abbrev chain : ℕ ⥤ GrpCat :=
  Functor.ofSequence (fun _ : ℕ => GrpCat.ofHom f)

abbrev Limit := (colimitCocone (chain f)).pt

def atStage (n : ℕ) : G →* Limit f := ((colimitCocone (chain f)).ι.app n).hom

theorem step (n : ℕ) (x : G) : atStage f (n+1) (f x) = atStage f n x := by
  have h := (colimitCocone (chain f)).w (homOfLE (Nat.le_succ n))
  rw [show (chain f).map (homOfLE (Nat.le_succ n)) = GrpCat.ofHom f from
    Functor.ofSequence_map_homOfLE_succ _ n] at h
  exact DFunLike.congr_fun (GrpCat.hom_ext_iff.mp h) x

theorem stages_cover (w : Limit f) : ∃ n x, atStage f n x = w := by
  refine Quot.inductionOn w ?_
  rintro ⟨n,x⟩
  exact ⟨n,x,rfl⟩

theorem map_add (n k : Nat) (x : G) :
    (chain f).map (homOfLE (Nat.le_add_right n k)) x = iter f k x := by
  induction k with
  | zero =>
    rw [show homOfLE (Nat.le_add_right n 0) = 𝟙 n from Subsingleton.elim _ _]
    exact DFunLike.congr_fun (GrpCat.hom_ext_iff.mp ((chain f).map_id n)) x
  | succ k ih =>
    rw [show homOfLE (Nat.le_add_right n (k+1)) =
      homOfLE (Nat.le_add_right n k) ≫ homOfLE (Nat.le_succ (n+k)) from Subsingleton.elim _ _,
        Functor.map_comp]
    rw [show (chain f).map (homOfLE (Nat.le_succ (n+k))) = GrpCat.ofHom f from
      Functor.ofSequence_map_homOfLE_succ _ (n+k)]
    change f ((chain f).map (homOfLE (Nat.le_add_right n k)) x) = f (iter f k x)
    rw [ih]

theorem stage_reflects_later (n : Nat) (x y : G) (eq : atStage f n x = atStage f n y) :
    ∃ k, iter f k x = iter f k y := by
  let h := isColimitOfPreserves (forget GrpCat) (colimitCoconeIsColimit (chain f))
  obtain ⟨m, g, em⟩ := (Types.FilteredColimit.isColimit_eq_iff' h x y).mp eq
  have e : n ≤ m := leOfHom g
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  have g' : g = homOfLE (Nat.le_add_right n k) := Subsingleton.elim _ _
  change (chain f).map g x = (chain f).map g y at em
  rw [g',map_add,map_add] at em
  exact ⟨k,em⟩

def stageCocone (g : ℕ → G →* Limit f) (hg : ∀ n x, g (n+1) (f x) = g n x) :
    Cocone (chain f) :=
  ⟨Limit f, NatTrans.ofSequence (fun n => GrpCat.ofHom (g n)) (by
    intro n
    change (chain f).map (homOfLE (Nat.le_succ n)) ≫ GrpCat.ofHom (g (n+1)) =
      GrpCat.ofHom (g n) ≫ ((Functor.const ℕ).obj (Limit f)).map (homOfLE (Nat.le_succ n))
    rw [show (chain f).map (homOfLE (Nat.le_succ n)) = GrpCat.ofHom f from
      Functor.ofSequence_map_homOfLE_succ _ n,
      show ((Functor.const ℕ).obj (Limit f)).map (homOfLE (Nat.le_succ n)) = 𝟙 (Limit f) by rfl,
      Category.comp_id]
    apply GrpCat.hom_ext
    apply DFunLike.ext
    intro x
    exact hg n x)⟩

def liftStages (g : ℕ → G →* Limit f) (hg : ∀ n x, g (n+1) (f x) = g n x) :
    Limit f →* Limit f :=
  ((colimitCoconeIsColimit (chain f)).desc (stageCocone f g hg)).hom

theorem liftStages_apply (g : ℕ → G →* Limit f) (hg : ∀ n x, g (n+1) (f x) = g n x)
    (n : Nat) (x : G) : liftStages f g hg (atStage f n x) = g n x := by
  have e := (colimitCoconeIsColimit (chain f)).fac (stageCocone f g hg) n
  exact DFunLike.congr_fun (GrpCat.hom_ext_iff.mp e) x

def advance : Limit f →* Limit f :=
  liftStages f (fun n => (atStage f n).comp f) (fun n x => step f n (f x))
def retreat : Limit f →* Limit f :=
  liftStages f (fun n => atStage f (n+1)) (fun n x => step f (n+1) x)

theorem advance_at (n : Nat) (x : G) : advance f (atStage f n x) = atStage f n (f x) :=
  liftStages_apply f _ _ n x
theorem retreat_at (n : Nat) (x : G) : retreat f (atStage f n x) = atStage f (n+1) x :=
  liftStages_apply f _ _ n x

def shift : MulAut (Limit f) :=
  { advance f with
    invFun := retreat f
    left_inv := by
      intro w
      obtain ⟨n,x,rfl⟩ := stages_cover f w
      change retreat f (advance f (atStage f n x)) = atStage f n x
      rw [advance_at,retreat_at,step]
    right_inv := by
      intro w
      obtain ⟨n,x,rfl⟩ := stages_cover f w
      change advance f (retreat f (atStage f n x)) = atStage f n x
      rw [retreat_at,advance_at,step] }

theorem stage_from_zero (n : Nat) (x : G) : atStage f n (iter f n x) = atStage f 0 x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change atStage f (n+1) (f (iter f n x)) = _
    rw [step,ih]

theorem shift_at (n : Nat) (x : G) : shift f (atStage f n x) = atStage f n (f x) :=
  advance_at f n x

private theorem offset_twist (E R g : G) (n : Nat) :
    twistStep f E R (endPrefix f E n * g * (endPrefix f R n)⁻¹) =
      endPrefix f E n * (iter f n E * f g * (iter f n R)⁻¹) * (endPrefix f R n)⁻¹ := by
  have E' : E * f (endPrefix f E n) = endPrefix f E n * iter f n E :=
    endPrefix_append f E n
  have R' : R * f (endPrefix f R n) = endPrefix f R n * iter f n R :=
    endPrefix_append f R n
  calc
    _ = (E * f (endPrefix f E n)) * f g * (R * f (endPrefix f R n))⁻¹ := by
      simp only [twistStep,map_mul,map_inv]
      group
    _ = _ := by rw [E',R']; group

/-- A twisted solution in the colimit implies a solution before taking the
colimit. No injectivity of f is used. -/
theorem base_solution (E R : G) (w : Limit f)
    (h : w = atStage f 0 E * shift f w * (atStage f 0 R)⁻¹) :
    ∃ z, z = E * f z * R⁻¹ := by
  obtain ⟨n,g,rfl⟩ := stages_cover f w
  rw [shift_at,← stage_from_zero f n E,← stage_from_zero f n R,
      ← map_inv,← map_mul,← map_mul] at h
  let z := endPrefix f E n * g * (endPrefix f R n)⁻¹
  have same : atStage f n z = atStage f n (twistStep f E R z) := by
    dsimp only [z]
    rw [offset_twist]
    simp only [map_mul,map_inv]
    exact congrArg (fun a => atStage f n (endPrefix f E n) * a *
          (atStage f n (endPrefix f R n))⁻¹) (by simpa only [map_mul,map_inv] using h)
  obtain ⟨k,eq⟩ := stage_reflects_later f n z (twistStep f E R z) same
  exact twist_descends f E R z k eq

#print axioms base_solution
#print axioms stage_reflects_later
#print axioms shift
end
end AK3.LabelReplay.Grounding.EndoLimit
