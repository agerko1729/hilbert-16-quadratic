import SurgeAngle261
import SurgeCheaper261
import SurgeView261
import SurgeStrip261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Surge
open FourCycles (DoubleParams)
variable {p:DoubleParams} {q C:ℝ} {m:Plane} {r:Slice}
namespace Sweep
open Chambers.Affine
variable {t:ℝ}
variable {u:Arc}
def vent (q C:ℝ) (u:Arc) (m:Plane):=m.1+C*u.2*m.2<0 ∧ 0<one q C u
theorem draft (h:Area q C r) (he:vel (F q C r) m=0) (hy:0<m.2):
    ∀ᶠ v in 𝓝 ((r,m),(0:ℝ)),vent q C (v.1.1,v.2) v.1.2:=by
  have hm:m.1<0:=by rw [(h.abscissa he).2.1];exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos h.k) h.fast) hy
  have hx:Continuous (fun v:(Slice×Plane)×ℝ=>v.1.2.1+C*v.2*v.1.2.2):=by fun_prop
  have hb:Continuous (fun v:(Slice×Plane)×ℝ=>one q C (v.1.1,v.2)):=by unfold one e a b K;fun_prop
  exact (hx.continuousAt.eventually_lt_const (by simpa using hm)).and
    (hb.continuousAt.eventually_const_lt (by simp [one];linarith only [h.k]))
theorem beyond (h:Area q C r) (hc:Clear q C (r,t)) (hv:vent q C (r,t) m) (ht:0<t)
    (hm:K r≤m.2) (hs:size q C (r,t)≤1) (hx:X q C (r,t)≤1+K r):
    K (move q C (r,t))<(send q C (r,t) m).2:=by
  have he:m.2<(Affine.act (inv (turn q C t)) m).2:=by
    have ha:m.2<(m.2+t*q*m.1)/B q C t:=by
      apply (lt_div_iff₀ hc.nz).mpr
      have hh:=mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ht h.hi) hv.1
      change 0<t*q*(m.1+C*t*m.2) at hh
      unfold B;linarith only [hh]
    apply ha.trans_eq
    unfold inv;rw [det_frame]
    simp [Affine.act,adj,turn];ring
  have ha:0<wy q C (r,t):=mul_pos (div_pos ht (sq_pos_of_pos hc.nz)) hv.2
  change X q C (r,t)*size q C (r,t)-1<size q C (r,t)*((Affine.act (inv (turn q C t)) m).2+wy q C (r,t))
  nlinarith only [mul_lt_mul_of_pos_left (lt_of_le_of_lt hm he) hc.height,hs,mul_pos ha hc.height,
    mul_le_mul_of_nonneg_right hx hc.height.le]
end Sweep
theorem range_small (h:Area q C r) {s:Slice} (hs:1<K s):(chart q C s).SmallRegion:=by
  have hp:=h.small
  have hr:(chart q C s).regular:=⟨hs,hp.hp.2⟩
  exact ⟨hr,hp.hq,hp.hQ,hp.hL⟩
theorem negative (hp:(chart q C r).SmallRegion) (he:vel (F q C r) m=0) (hy:K r<m.2):tr (F q C r) m<0:=by
  have ha:=hp.hp.1.trans hy
  have hb:=zero_lt_one.trans ha
  rw [←field_trace]
  exact (weight hp.hp ((field_eval (F q C r) m).trans he) hb.ne').trans_lt (div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hy))) hb)
theorem proveArea (hp:(chart q C r).SmallRegion) (he:Corners.Loaded 2 (F q C r) m) (hy:K r<m.2):Area q C r:=by
  rcases sit hp he with h|h|h
  · have hh:=begin hp h
    rwa [encode (q:=q) (r:=r) hp.hq hp.hp.1] at hh
  all_goals exact (hy.not_ge h.1.2.le).elim
end Chambers.Rock.Surge