import RootDivide261
import Mathlib.Tactic.Linarith

/-! Paired divided differences. Only the positive launches are
independent. At a root, its partner is another root. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.RootsChart
variable {X : Type} {f : X × ℝ → ℝ} {a b : ℕ → X → ℝ} {x : X} {m : ℕ}

def rem (f : X × ℝ → ℝ) (a b : ℕ → X → ℝ) : ℕ → X × ℝ → ℝ
  | 0 => f
  | i+1 => cut (cut (rem f a b i) (a i)) (b i)

def equations (m : ℕ) (f : X × ℝ → ℝ) (a b : ℕ → X → ℝ) (x : X) (i : Fin m) :=
  rem f a b i.val (x,a i.val x)

structure Paired (m : ℕ) (f : X × ℝ → ℝ) (a b : ℕ → X → ℝ) (x : X) : Prop where
  positive : ∀ j < m, 0 < a j x
  negative : ∀ j < m, b j x < 0
  ascending : ∀ i j, i < j → j < m → a i x < a j x
  descending : ∀ i j, i < j → j < m → b j x < b i x
  companion : ∀ j < m, f (x,a j x) = 0 → f (x,b j x) = 0

theorem Paired.kept (h : Paired m f a b x) {k : ℕ} (hk : k ≤ m)
    (he : ∀ j < k, f (x,a j x) = 0) {r : ℝ} (hn : ∀ j < k, r ≠ a j x ∧ r ≠ b j x) :
    rem f a b k (x,r) = 0 ↔ f (x,r) = 0 := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    have hl : k < m := hk
    have hka := h.positive k hl
    have hkb := h.negative k hl
    have hin := fun j (hj : j < k) => he j (Nat.lt_succ_of_lt hj)
    have ha : rem f a b k (x,a k x)=0 :=
      (ih hl.le hin (fun j hj => ⟨(h.ascending j k hj hl).ne',
        ((h.negative j (hj.trans hl)).trans hka).ne'⟩)).mpr (he k (by omega))
    have hb : rem f a b k (x,b k x)=0 :=
      (ih hl.le hin (fun j hj => ⟨(hkb.trans (h.positive j (hj.trans hl))).ne,
        (h.descending j k hj hl).ne⟩)).mpr (h.companion k hl (he k (by omega)))
    have hc : cut (rem f a b k) (a k) (x,b k x)=0 :=
      (cut_zero (z:=(x,b k x)) ha (hkb.trans hka).ne).mpr hb
    obtain ⟨h₁,h₂⟩ := hn k (by omega)
    rw [rem,cut_zero (z:=(x,r)) hc h₂,cut_zero (z:=(x,r)) ha h₁]
    exact ih hl.le hin (fun j hj => hn _ (Nat.lt_succ_of_lt hj))

theorem Paired.next (h : Paired m f a b x) (i : Fin m) (hp : ∀ j < i.val, f (x,a j x)=0) :
    equations m f a b x i=0 ↔ f (x,a i.val x)=0 := by
  refine h.kept i.isLt.le hp ?_
  exact fun j hj => ⟨(h.ascending _ _ hj i.isLt).ne',
    ((h.negative _ (hj.trans i.isLt)).trans (h.positive _ i.isLt)).ne'⟩

theorem Paired.all (h : Paired m f a b x) :
    equations m f a b x = 0 ↔ ∀ j < m, f (x,a j x)=0 := by
  constructor
  · intro he j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      exact (h.next ⟨j,hj⟩ (fun i hi => ih i hi (hi.trans hj))).mp (congrFun he ⟨j,hj⟩)
  intro he
  funext j
  exact (h.next j (fun i hi => he i (hi.trans j.isLt))).mpr (he _ j.isLt)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Chain (m : ℕ) (f : X × ℝ → ℝ) (a b : ℕ → X → ℝ) (x : X) : Prop where
  germ : Smooth f (x,0)
  pos : ∀ i < m, Smooth (a i) x
  neg : ∀ i < m, Smooth (b i) x
  za : ∀ i < m, a i x=0
  zb : ∀ i < m, b i x=0

theorem Chain.smooth_rem (h : Chain m f a b x) {i : ℕ} (hi : i ≤ m) :
    Smooth (rem f a b i) (x,0) := by
  induction i with
  | zero => exact h.germ
  | succ i ih =>
    exact cut_smooth (cut_smooth (ih (by omega)) (h.pos _ hi) (h.za _ hi)) (h.neg _ hi) (h.zb _ hi)

theorem Chain.smooth (h : Chain m f a b x) : Smooth (equations m f a b) x := by
  intro n
  apply contDiffAt_pi.mpr
  intro i
  have hp := h.smooth_rem i.isLt.le n
  rw [←h.za _ i.isLt] at hp
  exact hp.comp x (contDiffAt_id.prodMk (h.pos _ i.isLt n))

end Chambers.RootsChart
