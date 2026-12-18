import CrowdSame261
import OvalWing261

/-! The lone side cannot support a periodic orbit before
the crossing of its trace. In the negative-shear regime this
uses the high-ordinate placement test. -/
open Set
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {w : Binest.Data} {t : ℝ} {f : Coeff}
theorem Roots.drops (h : Roots w) (ho : Oval (w.chart t)) (ht : t<0) :
    ¬Carries (w.chart t) w.b := by
  intro hc
  have hr : 0<tr (w.F t) w.b := by rw [w.rateR h.B.ne'];exact div_pos (sub_pos.mpr (ht.trans h.right)) h.B
  let p := opp (w.chart t)
  have hz : vel p.make (-w.b)=0 := by unfold p;rw [opp_vel];exact (h.poles _).2.1
  have hs : tr p.make (-w.b)<0 := by unfold p;rw [opp_tr];exact neg_neg_of_pos hr
  have H : Wing p (-w.b) := ⟨ho.opp,ht,neg_pos.mpr h.sides.2.1,by rwa [←Tests.spec,field_eval],
    by rwa [←Tests.spec,field_trace],hc.opp⟩
  obtain ⟨r⟩ := H.roots
  have hy := H.right r
  have hw : r.s*w.B<1 := (lt_div_iff₀ h.B).mp (by simpa [Binest.Data.b,Chart.pt,neg_div] using hy)
  have hu := r.sum
  have hv := r.prod
  change -w.D= -t*(r.r+r.s) at hu
  change w.P*1= -t*r.r*r.s at hv
  have hp : 0< -t*r.r := mul_pos (neg_pos.mpr ht) r.hr
  have h₁ := mul_lt_mul_of_pos_left hw hp
  have h₂ := pos_of_mul_pos_right (right_form w ▸ h.right) h.B.le
  linarith only [h₁,h₂,hu,congrArg (fun z=>z*w.B) hv,mul_pos (neg_pos.mpr ht) (r.hr.trans r.hrs)]

theorem Roots.unmarked (h : Roots w) (ho : Oval (w.chart t)) (ht : t≠0) (hs : 0<tr (w.F t) w.b) :
    ¬Carries (w.chart t) w.b := by
  rcases lt_or_gt_of_ne ht with ht|ht
  · exact h.drops ho ht
  intro hc
  obtain ⟨G,hG,hg⟩ := carries_iff.mp hc
  have hh := ((signed_low ⟨ho,ht,h.full t⟩ (h.poles t).2.1 h.sides.2.1 hs.ne').2 _ hG hg).1
  rw [field_trace,neg_one_mul] at hh
  exact (neg_pos.mp hh).not_gt hs

theorem marked {x : SecWeak.Row} {i : Bool × Bool} (hj : JoinedIn U (orient i x.val) f) :
    ∃m,Suitable i f m ∧ equalCounts (sizes f m) := by
  let y : U := ⟨f,hj.target_mem⟩
  let e : Expansion := .inr (.inl (i,.inl (ConnectedComponents.mk x)))
  have hr : Represents (display i x) e := identifies_display i x
  have he := Represents.unique (decode_spec (display i x)) hr
  have h : ConnectedComponents.mk y=ConnectedComponents.mk (display i x) :=
    mk_eq_of_joined hj.symm.joined_subtype
  have hh := Capture.upper.decode_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    (ConnectedComponents.coe_eq_coe'.1 h) mem_connectedComponent
  have hw := decode_spec y
  rw [hh,he] at hw
  exact Names.mark hw
end Chambers.Fence.Crowd
