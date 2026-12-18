import BautinBoundary261

/-! No recurrent saddle chain occurs in any of the positive
T bands of the third-order locus. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin
open Chambers.Affine
open BautinBands (T Row canonical canonicalBand)
variable {a x p : Plane} {f g : Coeff} {M : Matrix2} {i : Row} {z : Mark}

def Sole (f : Coeff) (p : Plane) := ∀ x, vel f x=0 → tr f x^2<4*det f x → x=p

theorem Sole.pull (h : Pushes M x f g) (hg : Sole g (act M p+x)) : Sole f p := by
  intro t ht hd
  have he := h.eigenvalues t
  have hh := hg (act M t+x) (by rw [h.forward,ht,act_zero]) (by rwa [he.1,he.2])
  exact (show LeftInverse (act (inv M)) (act M) from fun t => inv_act M t h.nonsingular).injective
    (add_right_cancel hh)

theorem sole_push (h : Pushes M x f g) : Sole f 0 ↔ Sole g x := by
  constructor
  · intro hf
    apply Sole.pull h.inverse
    simpa using hf
  intro hg
  apply Sole.pull h
  simpa [act_zero] using hg

theorem Sole.scale {s : ℝ} (hf : Sole f p) (hs : s≠0) : Sole (s • f) p := by
  intro x hx hd
  rw [smul_tr,smul_det,mul_pow,mul_left_comm 4] at hd
  exact hf x (by simpa [vel,smul_hom,hs] using hx) ((mul_lt_mul_iff_right₀ (sq_pos_of_ne_zero hs)).mp hd)

theorem only_focus (ht : 0<T a.1 a.2) : Sole (F a) 0 := by
  intro t he hh
  apply unique_focus ht
  exact ⟨(field_eval _ _).trans he,by rwa [field_trace,field_det]⟩

theorem circuit_scale {s : ℝ} (hs : s≠0) (he : circuit f) : circuit (s • f) := by
  rcases lt_or_gt_of_ne hs with hn|hp
  · simpa only [smul_smul,mul_neg,mul_one,neg_neg] using scale_circuit (neg_pos.mpr hn) (reverse_circuit he)
  exact scale_circuit hp he

namespace Range
variable {q c : ℝ} (h : Range q c)
include h

theorem mismatch : Sky.Mismatch (opposite q c) := by
  intro l r hl hlA hAr he hW
  exact Comparison.mismatch _ h.hp (sub_pos.mpr h.upper) (by
    change 1-q≠2/3; intro he;exact h.third (by linarith)) h.star h.alpha h.beta h.both hl hlA hAr he hW

theorem theta_ne : (opposite q c).θ≠0 := by
  have h₀ := sub_pos.mpr h.upper
  have h₁ := h.lower
  have h₂ : 0<4-2*q := by linarith [h.upper]
  have hc := h.damping
  rw [h.theta]
  exact div_ne_zero (mul_ne_zero h.third h.strength) (by positivity)

theorem sky (hl : leadingTag (model (opposite q c))=2)
    (hd : 0<det (model (opposite q c)) (shift q c)) : Sky.Upper (opposite q c) := by
  obtain ⟨hq,hC⟩ := high _ hl
  refine ⟨hq,h.upper,div_pos h.hp.1 h.lower,hC,?_⟩
  intro v hv hy
  rcases hv.2.2 with ⟨hp,hs⟩|he
  swap
  · exact he.1
  have he := (finite_zero hp.ne' hv.2.1).2
  have hh := Sky.axial h hq hC (div_nonneg hy hp.le) he
  have hr : Wheel.Hyperbola.center (opposite q c)=shift q c := by
    have hc := h.damping
    have hq := h.lower
    ext <;> simp [Wheel.Hyperbola.center,shift,opposite,A,scale]
    field_simp
  rw [hh,hr] at hs
  exact (hd.not_gt hs).elim

theorem absent (hf : good (model (opposite q c))) (hg : Sole (model (opposite q c)) (shift q c))
    (hb : vel (model (opposite q c)) (shift q c)=0)
    (ht : tr (model (opposite q c)) (shift q c)=0)
    (hd : 0<det (model (opposite q c)) (shift q c)) :
    ¬circuit (model (opposite q c)) := by
  intro he
  obtain ⟨N⟩ := network_of_circuit he
  by_cases hl : leadingTag (model (opposite q c))=2
  · exact (h.sky hl hd).no_pivot h.hp h.theta_ne h.mismatch N h.hp.1.le (N.pivot_of_one hf.1 hf.2 hg)
  obtain ⟨v,K,hv,h₁,hK,_⟩ := Wheel.anchored_network (N.interior hf.1 hl) hf.2 hf.1 hb hd
  rw [Node.Focus,trace_jac,determinant_jac] at h₁
  rw [hg _ hv h₁] at hK
  exact h.missing hf hb ht hd _ hK

end Range

theorem canonical_absent (ha : a∈BautinBands.canonical) (ht : 0<T a.1 a.2) : ¬circuit (F a) := by
  obtain ⟨u,n,M,h,hM⟩ := choice ha
  let q := u/(1+u)
  let c := n/(1+u)
  let f := scale q c • horizontal u n
  let g := model (opposite q c)
  let v := shift q c
  have hm : Pushes (basis q c) v f g := h.push
  have hf : good f := smul_good h.opp.nz (push_good hM.inverse ((good_iff a ha.1).mpr ha))
  have hz : vel f 0=0 ∧ tr f 0=0 ∧ 0<det f 0 := by
    simp [f,vel,hom,horizontal,tr,det]
    exact h.opp.nz
  have hv := hm.eigenvalues 0
  have he := hm.forward 0
  rw [act_zero,zero_add] at hv he
  rw [hz.1,act_zero] at he
  have hg := (sole_push hm).mp (((sole_push hM).mpr (only_focus ht)).scale h.opp.nz)
  intro hh
  exact h.opp.absent (push_good hm hf) hg he (hv.1.trans hz.2.1) (hv.2.symm ▸ hz.2.2)
    (hm.orbital.carry_circuit (circuit_scale h.opp.nz (hM.inverse.orbital.carry_circuit hh)))

theorem positive_clean (hz : z∈Weak) (ht : 0<T (data z).1.1 (data z).1.2) : Hopf.Clean z.1 z.2 :=
  clean_from_canonical hz ht (canonical_absent (data_chart hz).1.1 ht)

def Positive (i : Row) := i≠.one ∧ i≠.two

theorem Positive.clean (hi : Positive i) (hz : z∈region i) : Hopf.Clean z.1 z.2 := by
  obtain ⟨ha,hb⟩ := (region_iff _ _).mp hz
  apply positive_clean ha
  have h := hb.2.1
  change T _ _∈BautinBands.base i at h
  cases i
  · exact (hi.1 rfl).elim
  · exact (hi.2 rfl).elim
  · exact h.1
  · exact h.1
  · exact lt_trans (by norm_num : (0:ℝ)<1/2) h.1
  · exact h.1
  exact lt_trans (by norm_num : (0:ℝ)<3/4) h

theorem Positive.germ (hi : Positive i) (hz : z∈region i) : PathGerm (Hopf.side 1 3) z := by
  have h := ((region_iff _ _).mp hz).1
  exact (hi.clean hz).three_germ h.2.2.2.2.1 h.2.2.2.2.2.1 (by rw [mul_one];exact h.2.2.2.2.2.2.1)

theorem Positive.unique (hi : Positive i) {x y : Hopf.side 1 3} {p q : Mark}
    (hp : p∈region i) (hq : q∈region i)
    (hx : Access (Hopf.side 1 3) (Hopf.side 1 3) x p)
    (hy : Access (Hopf.side 1 3) (Hopf.side 1 3) y q) :
    ConnectedComponents.mk x=ConnectedComponents.mk y :=
  wall_selection (connected i).isConnected.isPreconnected Subset.rfl (fun _ h => hi.germ h)
    hp hq (hx.selects Subset.rfl (hi.germ hp)) (hy.selects Subset.rfl (hi.germ hq))

end Chambers.Bautin

