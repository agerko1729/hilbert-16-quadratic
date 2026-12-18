import SctConstrict261

/-! Contraction of a signed sink to a weak focus in
    the high-index or negative-tilt sectors. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct
open Wheel Chambers.Affine
open Node.Elliptic (Related Sole)
variable {f : Coeff}

theorem OpenShallow.high (h : 0<f 10) (hv : f 10<3*f 3) : OpenShallow f := by
  have hx : Continuous (fun f : Coeff => f 10-3*f 3) := by fun_prop
  filter_upwards [(continuous_apply 10).continuousAt.eventually_const_lt h,
    hx.continuousAt.eventually_lt_const (sub_neg.mpr hv)] with g hg hv hh _ w hw
  have hm : (project g).q<1/3 := hw.1.2.1.2.1
  rw [hh.coefs.1,div_lt_iff₀ hg] at hm
  linarith only [hv,hm]

theorem OpenShallow.negative (h : mixed f<0) : OpenShallow f := by
  have hc : Continuous mixed := by unfold mixed;fun_prop
  filter_upwards [hc.continuousAt.eventually_lt_const h] with g hg hh hv
  rw [hh.coefs.2.1] at hv
  exact ((div_neg_of_neg_of_pos hg (sq_pos_of_ne_zero hh.mixed)).not_gt hv).elim

theorem reverse_infty (h : ¬badInfinity (reverse f)) : ¬badInfinity f := by
  intro he;apply h
  apply (mirror_push (-f)).infinity
  simpa only [neg_one_smul] using scale_badInfinity (-1:ℝ) he

namespace Base
variable {P : Base} {t : ℝ}

def openBack (P : Base) := P.k<3*P.w ∨ P.d*P.k<P.z*(P.k+2*P.w)

theorem Valid.shallow (v : P.Valid) (h : P.openBack) (ht : t≤0) : OpenShallow (P.prepared t) := by
  rcases h with h|h
  · exact OpenShallow.high v.slope h
  apply OpenShallow.negative
  change (P.d-2*P.z+t*P.k)*P.k+P.z*(P.k-2*P.w)<0
  linarith only [h,mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg P.k)]

theorem backRotor (P : Base) (ht : t∈Ico 0 (P.stop 0)) : Rotor (P.F 0 t) := by
  have hv := vertical (show |t|<P.stop 0 by rw [abs_of_nonneg ht.1];exact ht.2)
  have hd : 0<P.C 0 := by rw [normC];positivity
  have h := (lt_div_iff₀ hd).mp ht.2
  have hf : Node.Focus (jac (P.F 0 t) 0) := by
    rw [Node.Focus,trace_jac,determinant_jac,←sub_pos,P.test]
    nlinarith only [h,mul_nonneg ht.1 hd.le]
  have hu : 0<(jac (P.F 0 t) 0).1.2 := by
    rw [F,Node.jac_left];simpa [B,W,SecWeak.S,act,jac,compose] using hv
  exact ⟨P.origin _ _,fun _ hp => pos_of_mul_pos_right (hf.sign hp) hu.le⟩

theorem Loose.back (v : P.Loose) (hz : P.z<0) (ht : t∈Ico 0 (P.stop 0))
    (hx : OpenShallow (P.op.prepared (-t))) : Constrict.Route (P.F 0 t) := by
  have hv := v.op.valid (neg_pos.mpr hz)
  have hg := hv.shears (-t)
  have hc := hv.backFace (t:= -t) (by rw [P.op_stop,abs_neg,abs_of_nonneg ht.1];exact ht.2)
  rw [P.op_shear] at hg
  have hs := sole_reverse (hv.sole (e:=0) le_rfl (-t))
  rw [P.op_shear,reverse_twice] at hs
  exact ⟨hs,P.backRotor ht,by rw [mark];exact mul_nonneg ht.1 (by positivity),
    reverse_infty (fun e => hc.sector.infty.1 (hg.infinity e)),
    (Node.left_tag (P.norm le_rfl _) _).trans (v.gap.nodal _),
    by simpa only [reverse_twice] using hx.pull hc hg P.op.detA⟩

theorem Loose.contract (v : P.Loose) (hz : P.z<0) (ht : t∈Ioo 0 (P.stop 0))
    (hx : ∀ s∈Icc 0 t, OpenShallow (P.op.prepared (-s)))
    (hj : JoinedIn U f (P.F 0 t)) (ho : (field f).cycles.encard=1) :
    Related f P.W ∧ Constrict.Stored P.W := by
  have h := v.back hz ⟨ht.1.le,ht.2⟩ (hx _ (right_mem_Icc.mpr ht.1.le))
  have hu := hj.target_mem
  have hn := Node.Elliptic.one_at hj h.sole ho
  have hr := regular_forced hu h.sole.1 (hn.trans_ne one_ne_zero)
  have ha : Constrict.Stored (P.F 0 t) :=
    ⟨h,fun he => (regular_iff _).mp hu (.inr (.inr (.inr he))),Sct.trapped hr h.rotor h.sole.2.1⟩
  have hh : Related f (P.F 0 t) := (Duet.Hyper.near_join hu).mono fun _ h _ _ => hj.trans h
  rw [←P.start 0]
  apply Constrict.continue_path ha hh (isPreconnected_Icc.image _ (P.continuousF 0).continuousOn)
    (mem_image_of_mem _ (right_mem_Icc.mpr ht.1.le)) (mem_image_of_mem _ (left_mem_Icc.mpr ht.1.le))
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨v.back hz ⟨hs.1,hs.2.trans_lt ht.2⟩ (hx s hs),P.advance hs.2⟩

theorem Loose.finish (v : P.Loose) (hz : P.z<0) (ht : P.first<0)
    (h : Related f P.W ∧ Constrict.Stored P.W) : negativeAccess f := by
  have hc : P.Calm := ⟨v,h.2.clean (SecWeak.origin ..).2.1 (P.value.trans_lt ht),ht⟩
  exact hc.negative hz.le (h.1.approaches hc.available)

end Base
end Chambers.Sct
