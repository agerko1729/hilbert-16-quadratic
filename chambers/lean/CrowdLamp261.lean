import CrowdHatch261
/-! The strict trace signs on the secant cone are open. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Bench
open SecPair.Base
variable {P : SecPair.Base} {f : Coeff}
def quad (P : SecPair.Base) (q : Plane) := P.a*q.1^2-(P.d-P.r*P.u)*q.1*q.2+P.v*q.2^2
def glow (P : SecPair.Base) (q : Plane) := (P.d*q.1+bias P*q.2)*q.2

theorem Lit.global (h : Lit P) (w : Lobe P) (q : Plane) (hq : q≠0) :
    0<quad P q ∨ 0<glow P q := by
  by_cases hy : q.2=0
  · have hx : q.1≠0:=fun he=>hq (Prod.ext he hy)
    left;simpa [quad,hy] using mul_pos w.peg (sq_pos_of_ne_zero hx)
  let z:=q.1/q.2
  have he : cone P z*q.2^2=quad P q := by unfold z cone quad;field_simp
  have hf : lamp P z*q.2^2=glow P q := by unfold z lamp glow;field_simp
  rcases lt_or_ge 0 (cone P z) with hb|hb
  · exact .inl (he ▸ mul_pos hb (sq_pos_of_ne_zero hy))
  exact .inr (hf ▸ mul_pos (h _ hb) (sq_pos_of_ne_zero hy))

theorem Lit.near (h : Lit P) (w : Lobe P) : ∀ᶠQ in 𝓝 P,Lit Q := by
  have hc : Continuous (fun p : SecPair.Base×Plane=>quad p.1 p.2) := by
    unfold quad a d x u r v SecWeak.A;fun_prop
  have hd : Continuous (fun p : SecPair.Base×Plane=>glow p.1 p.2) := by
    unfold glow bias a d x u r v SecWeak.A;fun_prop
  have ha : ∀ᶠQ in 𝓝 P, ∀q∈Metric.sphere (0:Plane) 1,0<quad Q q ∨ 0<glow Q q := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro q hq
    rcases h.global w q (by intro he;simp [he] at hq) with hb|hb
    · exact ((hc.tendsto (P,q)).eventually (eventually_gt_nhds hb)).mono fun _ h=>.inl h
    exact ((hd.tendsto (P,q)).eventually (eventually_gt_nhds hb)).mono fun _ h=>.inr h
  filter_upwards [ha] with Q hq z hz
  let p:Plane:=(z,1)
  let c:=‖p‖⁻¹
  have hp : p≠0 := by simp [p]
  have he : c • p ∈ Metric.sphere (0:Plane) 1 := by simp [c,norm_smul,norm_ne_zero_iff.mpr hp]
  rcases hq _ he with h|h
  · rw [show quad Q (c • p)=c^2*cone Q z by simp [quad,p,cone];ring] at h
    exact (hz.not_gt (pos_of_mul_pos_right h (sq_nonneg _))).elim
  rw [show glow Q (c • p)=c^2*lamp Q z by simp [glow,p,lamp];ring] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)
end Chambers.Fence.Crowd.Bench
