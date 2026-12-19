import SkiesJetExit261
import SkiesLineChange261

/-! Strict damping at simultaneous zero trace of the middle
focus and the finite saddle. A bounded circuit is excluded
by the same potential as a periodic orbit. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet.Table
variable (P:Table) {x:ℝ}
def linkR (x:ℝ):=x^P.p*(P.A-x)*(x+P.v)
def forceR (x:ℝ):=P.k*x^P.p*P.pi x/x
def H0:=P.r/(P.k*P.linkR 1)
def gap (x:ℝ):=P.H0*P.forceR x-P.damp x
theorem linkR_one:0<P.linkR 1:=by
  unfold linkR;rw [Real.one_rpow,one_mul];exact mul_pos P.apos (add_pos zero_lt_one P.side)
theorem H0_pos:0<P.H0:=div_pos P.rpos (mul_pos P.kpos P.linkR_one)
theorem slack (h:P.Aligned) (ho:P.Opened):2*P.B+P.v<P.A:=by
  apply lt_of_mul_lt_mul_left _ P.kpos.le
  have hh:=P.he h
  have hi:=P.small ho
  have hw:=mul_le_mul_of_nonneg_left P.time P.rpos.le
  unfold U0 b k r at *;linarith only [hh,hi,hw]
theorem linkR_mono (h:P.Aligned) (ho:P.Opened):StrictMonoOn P.linkR (Ioc 0 P.B):=by
  intro y hy z hz he
  have hs:0<P.A-P.v-y-z:=by linarith only [P.slack h ho,hy.2,hz.2]
  have hh:(P.A-y)*(y+P.v)<(P.A-z)*(z+P.v):=by linarith only [mul_pos (sub_pos.mpr he) hs]
  have hg:=mul_pos (sub_pos.mpr (hy.2.trans_lt P.lt)) (add_pos hy.1 P.side)
  unfold linkR;rw [mul_assoc,mul_assoc]
  exact mul_lt_mul (Real.rpow_lt_rpow hy.1.le he P.power) hh.le hg (Real.rpow_nonneg hz.1.le _)
theorem gap_eq (hb:P.h=P.B) (x:ℝ):P.gap x=P.H0*P.k*((x-1)*(P.linkR x-P.linkR 1))*(P.B-x)/x:=by
  have he:P.r=P.H0*P.k*P.linkR 1:=by unfold H0;field_simp [P.kpos.ne',P.linkR_one.ne']
  unfold gap damp forceR pi G
  rw [hb,he];unfold linkR;ring
theorem gap_pos (h:P.Aligned) (ho:P.Opened) (hb:P.h=P.B) (hx:x∈Ioo 0 P.B) (he:x≠1):0<P.gap x:=by
  rw [P.gap_eq hb]
  have hm:=P.linkR_mono h ho
  have hj:0<(x-1)*(P.linkR x-P.linkR 1):=by
    rcases lt_or_gt_of_ne he with he|he
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr he) (sub_neg.mpr (hm ⟨hx.1,hx.2.le⟩ ⟨zero_lt_one,P.gt.le⟩ he))
    exact mul_pos (sub_pos.mpr he) (sub_pos.mpr (hm ⟨zero_lt_one,P.gt.le⟩ ⟨hx.1,hx.2.le⟩ he))
  exact div_pos (mul_pos (mul_pos (mul_pos P.H0_pos P.kpos) hj) (sub_pos.mpr hx.2)) hx.1
theorem gap_nonneg (h:P.Aligned) (ho:P.Opened) (hb:P.h=P.B) (hx:x∈Ioc 0 P.B):0≤P.gap x:=by
  rcases hx.2.eq_or_lt with rfl|hh
  · simp [P.gap_eq hb]
  rcases eq_or_ne x 1 with rfl|he
  · simp [P.gap_eq hb]
  exact (P.gap_pos h ho hb ⟨hx.1,hh⟩ he).le

def speed (x:Plane):=x.1*x.1^P.p*x.2
def cost (x:ℝ):=P.k*Patch.primitive P.p P.point x
def arg (x:Plane):= -P.H0*P.speed x-P.H0^2*P.cost x.1
def heat (x:Plane):=(1+P.H0*P.speed x)*Real.exp (P.arg x)
def burn (x:Plane):=P.H0^2*(P.speed x)^2*Real.exp (P.arg x)*P.gap x.1
variable {f:ℝ→Plane} {t a:ℝ}
theorem dheat (hx:0<(f t).1) (hf:HasDerivAt f (a • P.dyn (f t)) t):
    HasDerivAt (P.heat ∘ f) (a*P.burn (f t)) t:=by
  have h₁:HasDerivAt (fun t=>(f t).1) (a*(-(f t).1*(f t).2)) t:=hf.fst
  have h₂:HasDerivAt (fun t=>(f t).2) (a*(P.fire (f t).1+P.damp (f t).1*(f t).2+P.k*(f t).2^2)) t:=hf.snd
  have hu:HasDerivAt (P.speed ∘ f) (a*(P.forceR (f t).1+P.damp (f t).1*P.speed (f t))) t:=by
    apply ((h₁.mul (h₁.rpow_const (p:=P.p) (.inl hx.ne'))).mul h₂).congr_deriv
    rw [Real.rpow_sub_one hx.ne'];unfold forceR fire speed k;dsimp;field_simp;ring
  have hv:HasDerivAt (fun t=>P.cost (f t).1) (-a*P.speed (f t)*P.forceR (f t).1) t:=by
    apply (((Patch.fixed (x:=P.point) P.power _ hx).comp t h₁).const_mul P.k).congr_deriv
    rw [Patch.potential,Patch.expansion,show 2*P.p=P.p+P.p by ring,Real.rpow_add hx]
    unfold speed forceR pi G point;ring
  have hw:=((hu.const_mul (-P.H0)).sub (hv.const_mul (P.H0^2))).exp
  apply (((hu.const_mul P.H0).const_add 1).mul hw).congr_deriv
  unfold burn arg gap;dsimp;ring
end Chambers.Skies.Median.Jet.Table