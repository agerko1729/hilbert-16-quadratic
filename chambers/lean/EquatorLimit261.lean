import Cluster261
import DiskZeros261
import Boundary261
import Rates261

/-! When the possible limits at positive infinite time are on the
equator, the angular primitive and the finite set of exceptional
levels force convergence to a single zero. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Limit

def rate (V : Space → ℝ) (f : Coeff) (p : Space) : ℝ :=
  fderiv ℝ V p (compact f p)

theorem rate_cont {V : Space → ℝ} (h : ContDiff ℝ 1 V) (f : Coeff) :
    Continuous (rate V f) := by
  have hc : Continuous (compact f) := by unfold compact radial hom; fun_prop
  exact (h.continuous_fderiv one_ne_zero).clm_apply hc

variable {f : Coeff} {z : ℝ → Space} {p q : Space}

theorem rate_formula (hz : Solution f z) {V : Space → ℝ} (h : ContDiff ℝ 1 V) (t : ℝ) :
    HasDerivAt (V ∘ z) (rate V f (z t)) t :=
  ((h.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hz.ode t)

theorem unique_value (hz : Solution f z) {V : Space → ℝ} (h : ContDiff ℝ 1 V)
    {S : Set Space} (hs : S.Finite)
    (hp : ∀ p ∈ omega z, p ∉ S → 0 < rate V f p) :
    (V '' omega z).Subsingleton := by
  have hle (a b : Space) (ha : a ∈ omega z) (hb : b ∈ omega z) : V b ≤ V a := by
    by_contra! he
    obtain ⟨d,hd,hd'⟩ := (Ioo_infinite he).exists_notMem_finite (hs.image V)
    obtain ⟨r,hr,hdr,h'r⟩ :=
      crossing hz ha hb h.continuous (rate_cont h f) (rate_formula hz h) hd.1 hd.2
    exact (hp r hr (fun hh => hd' ⟨r,hh,hdr⟩)).not_ge h'r
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
  exact le_antisymm (hle b a hb ha) (hle a b ha hb)

theorem finite_collapse (hz : Solution f z) (hfin : (omega z).Finite) :
    (omega z).Subsingleton := by
  intro a ha b hb
  by_contra hn
  have hs : ContDiff ℝ 1 (fun p => dot p (a-b)) := by unfold dot; fun_prop
  have hu := unique_value hz hs hfin (fun _ h he => (he h).elim)
  have he : dot a (a-b) = dot b (a-b) := hu ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
  have hlt := Lyap.dot_pos (sub_ne_zero.mpr hn)
  rw [Lyap.dot_sub,he,sub_self] at hlt
  exact lt_irrefl _ hlt

theorem equator_end (hz : Solution f z) (hfin : (fixed f).Finite)
    (he : ∀ p ∈ omega z, p.2 = 0) :
    (omega z).Subsingleton := by
  have hs : ContDiff ℝ 1 (primitive f) := by unfold primitive; fun_prop
  have hreg : ∀ p ∈ omega z, p ∉ fixed f → 0 < rate (primitive f) f p := by
    intro p hp hn
    obtain ⟨x,hx,rfl,ht⟩ := travels hz hp
    have hm := hx.trajectory (s:=0) (fun h => hn ⟨hx.mem 0,h⟩)
    obtain ⟨hr,hr'⟩ := hm.boundary_rate 0 (he _ hp)
    rwa [(rate_formula hx hs 0).unique hr]
  have hc := unique_value hz hs hfin hreg
  apply finite_collapse hz
  apply hfin.subset
  intro p hp
  by_contra hn
  obtain ⟨x,hx,rfl,ht⟩ := travels hz hp
  have hz' : primitive f ∘ x = fun _ => primitive f (x 0) :=
    funext fun t => hc ⟨x t,ht t,rfl⟩ ⟨x 0,hp,rfl⟩
  have hh := rate_formula hx hs 0
  rw [hz'] at hh
  exact (hreg _ hp hn).ne' (hh.unique (hasDerivAt_const _ _))

end Chambers.Limit
