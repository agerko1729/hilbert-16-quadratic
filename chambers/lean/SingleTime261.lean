import SingleBoat261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.TraceWall
open Chambers.Affine
variable {f g : Coeff} {p q : Plane} {d e c : ℝ} {M : Matrix2} {u : Plane}
theorem frame_scale (h : Pushes M u f g) (c : ℝ) : Pushes M u (c • f) (c • g) := by
  refine ⟨h.nonsingular,fun z => ?_⟩
  have ha := h.action z
  have he := congrArg Prod.fst ha
  have hf := congrArg Prod.snd ha
  ext <;>simp [pairH,hom,act] at he hf ⊢
  · linear_combination c*he
  linear_combination c*hf

theorem origin_scale (hc : c≠0) : vel (c • f) p=0 ↔ vel f p=0 := by
  rw [vel,smul_hom,smul_eq_zero,or_iff_right hc];rfl

theorem Fair.stretch (h : Fair f) (hc : c≠0) : Fair (c • f) := by
  have ht := (show Continuous (fun g:Coeff=>c⁻¹ • g) by fun_prop).tendsto (c • f)
  rw [inv_smul_smul₀ hc] at ht
  filter_upwards [ht.eventually h] with g hg hn
  apply (scale_U (inv_ne_zero hc) g).mp
  apply hg
  intro h
  have hh := scale_badFinite hc h
  rw [smul_inv_smul₀ hc] at hh
  exact hn hh

theorem At.stretch (h : At f p d) (hc : 0<c) : At (c • f) p d := by
  refine ⟨(origin_scale hc.ne').mpr h.zero,?_,?_,h.ne⟩
  · rw [smul_tr,mul_left_comm]
    exact mul_nonneg hc.le h.sign
  rw [smul_det];exact mul_pos (sq_pos_of_pos hc) h.pos

theorem Wall.stretch (h : Wall f p q d e) (hc : 0<c) : Wall (c • f) p q d e := by
  refine ⟨?_,?_,h.fair.stretch hc.ne',h.first.stretch hc,h.other.stretch hc,h.distinct,?_⟩
  · intro x hx
    rw [smul_det]
    exact mul_ne_zero (pow_ne_zero _ hc.ne') (h.simple x ((origin_scale hc.ne').mp hx))
  · intro he
    have hh := scale_badInfinity c⁻¹ he
    rw [inv_smul_smul₀ hc.ne'] at hh
    exact h.infinity hh
  rintro x ⟨hx,hd,ht⟩
  rw [smul_det] at hd
  rw [smul_tr] at ht
  exact h.weak x ⟨(origin_scale hc.ne').mp hx,pos_of_mul_pos_right hd (sq_nonneg _),(mul_eq_zero.mp ht).resolve_left hc.ne'⟩

theorem Wall.dial (h : Wall f p q d e) (hc : 0<c) :
    JoinedIn (locus d e) (f,p,q) (c • f,p,q) := by
  let L := fun t:ℝ => (Binest.Simul.mix 1 c t • f,p,q)
  have ht : Continuous L := by unfold L Binest.Simul.mix;fun_prop
  apply JoinedIn.ofLine ht.continuousOn (by simp [L,Binest.Simul.start]) (by simp [L,Binest.Simul.finish])
  rintro _ ⟨t,ht,rfl⟩
  exact h.stretch (Binest.Simul.above zero_lt_one hc ht)
end Chambers.TraceWall