import SctCarryTrap261
import SctForbidden261

/-! A positive first focal value and strict outer barrier
    prevent collision of the outgoing directions at infinity. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Base
open Node.Elliptic (Trap key)
variable (P : Base)
def displace (t : ℝ) : Base := (((P.a,P.b+t),(P.h-P.z*t,P.d)),P.z)
def turn := (P.d-P.z)*P.k-2*P.z*P.w
theorem drift (t : ℝ) : (P.displace t).turn=P.turn-2*P.z*t := by
  unfold turn w k displace a b z d;ring

theorem shift : Tendsto P.displace (𝓝[>] (0:ℝ)) (𝓝 P) := by
  have hc : Continuous P.displace := by unfold displace;fun_prop
  have he : P.displace 0=P := by simp [displace,a,b,h,d,z]
  simpa only [he] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

variable {P}
theorem Valid.shift (v : P.Valid) : ∀ᶠ t in 𝓝[>] (0:ℝ), (P.displace t).Valid ∧ (P.displace t).turn≠0 := by
  have hk : Continuous (fun p : Base => p.w-p.k) := by unfold w k a b z d;fun_prop
  have hh : Continuous (fun p : Base => (-p.h)^2-4*p.a*p.b) := by unfold a b h;fun_prop
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), (P.displace t).turn≠0 := by
    by_cases he : P.turn=0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [drift,he,zero_sub];have := v.pos;change 0<t at ht
      exact neg_ne_zero.mpr (by positivity)
    have hu : Continuous turn := by unfold turn k w d z a b;fun_prop
    exact P.shift.eventually (hu.continuousAt.eventually_ne he)
  filter_upwards [ht,P.shift.eventually (hk.continuousAt.eventually_lt_const (sub_neg.mpr v.middle)),
    P.shift.eventually (hh.continuousAt.eventually_lt_const (sub_neg.mpr v.gap.2))] with t ht hk hh
  refine ⟨⟨⟨v.gap.1,sub_neg.mp hh⟩,?_,sub_neg.mp hk,v.pos⟩,ht⟩
  have hv := v.zero
  unfold cubic at hv
  change P.z^3-P.d*P.z^2+(1+(P.b+t)-P.a)*P.z+(P.h-P.z*t-P.d)=0
  linear_combination hv

theorem Valid.key (v : P.Valid) (ht : P.turn≠0) : key (P.prepared 0)≠0 := by
  rw [show Node.Elliptic.key (P.prepared 0)=P.k*(P.k+P.w)*(P.k+2*P.w)*P.turn by
    simp [Node.Elliptic.key,prepared,turn];left;ring]
  have := v.width;have := v.slope;exact mul_ne_zero (by positivity) ht

theorem Valid.max_width (v : P.Valid) (h : Trap P.W) (hp : 0<P.first) : 2*P.w≤P.k := by
  by_contra! hn
  have hk : Continuous (fun p : Base => p.k-2*p.w) := by unfold w k a b z d;fun_prop
  have hw := ((contW.tendsto P).comp P.shift).eventually (h.near (SecWeak.rotor ..))
  obtain ⟨t,⟨u,hu⟩,hw,hf,hk⟩ := (v.shift.and (hw.and ((P.shift.eventually
    (cont_first.continuousAt.eventually_const_lt hp)).and (P.shift.eventually
    (hk.continuousAt.eventually_lt_const (sub_neg.mpr hn)))))).exists
  let Q := P.displace t
  have hs := u.gap.sole (-Q.d)
  have ha := u.shears 0
  rw [start] at ha
  exact blocked ha (u.face le_rfl) (u.key hu) u.slope (sub_neg.mp hk) hs
    (SecWeak.origin ..).2.1 (u.gap.leading _) (SecWeak.rotor ..) (hw hs.1) (hf.trans_eq Q.value.symm)

end Chambers.Sct.Base
