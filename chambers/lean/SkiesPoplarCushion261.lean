import SkiesRowanAvoid261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Poplar
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (speed pull)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}

open Bautin.Sky (off dip g res)
open Bautin.Sky.Pull (Q_D Qy)
open FourCycles.Confinement (c₁ c₂)
variable {v:Flight p}

open Bautin.Sky.Pull (Rm RV QV)
open Yew (factor)
open Dune.Course (Lift)
open Larch.Dent (cut lip cuff arc width shut)
variable {a b r:ℝ}

theorem smooth (a y:ℝ) (hy:0<y):HasDerivAt (Larch.Dent.cut a) (Larch.Dent.lip a y/y) y:=by
  have ht:=(hasDerivAt_const y ((a/2)^2)).fun_sub (((hasDerivAt_id' y).sub_const a).pow 2)
  apply (((hasDerivAt_const y a).fun_sub (hasDerivAt_id' y)).fun_mul ((Larch.Dent.cuff_D _).comp y ht)).congr_deriv
  simp only [Larch.Dent.lip,cuff,width,comp_apply,Pi.pow_apply];field_simp;ring
def bend (v:Flight p) (a y:ℝ):=Larch.Dent.cut a y/(y*Yew.speed v y)
def amount (v:Flight p) (a y:ℝ):= -Larch.Dent.lip a y/y+factor v y*Larch.Dent.cut a y
def shift (v:Flight p) (a y:ℝ):=(bend v a y*(Rm p (v.tangent y) y-v.ratioTerm y*y^2)-amount v a y)/Yew.speed v y
theorem slope (v:Flight p) (a:ℝ) (hy:0<y):HasDerivAt (bend v a) (shift v a y/y) y:=by
  have hj:=Q_D (v.tangent_rate hy) p
  have hh:HasDerivAt (Yew.speed v) (y^2*(v.ratioTerm y/y)+Qy p (v.tangent y) y) y:=hj
  have hq:0<Yew.speed v y:=v.run_pos hy
  apply ((smooth a y hy).fun_div ((hasDerivAt_id' y).fun_mul hh) (mul_pos hy hq).ne').congr_deriv
  unfold shift bend amount
  field_simp
  linear_combination -Larch.Dent.cut a y*(Yew.weight v hy)
theorem quiet (v:Flight p) (ha:0<a) (hy:y∉Larch.Dent.arc a):bend v a y=0∧shift v a y=0:=by
  simp [bend,shift,amount,(shut ha hy).1,(shut ha hy).2]
theorem calm (v:Flight p) (a:ℝ) (hy:0<y):ContinuousAt (shift v a) y:=by
  have hB:ContinuousAt (bend v a) y:=(slope v a hy).continuousAt
  have hC:=Yew.velocity v hy
  have hq:0<Yew.speed v y:=v.run_pos hy
  have hA:ContinuousAt (amount v a) y:=by
    have hk:ContinuousAt (factor v) y:=(Yew.regular (d:=0) (e:=0) v hy).1
    unfold amount Larch.Dent.cut Larch.Dent.lip cuff width;fun_prop (disch:=positivity)
  have hf:ContinuousAt v.tangent y:=(v.tangent_rate hy).continuousAt
  have hg:=v.ratioTerm_cont hy
  unfold shift Rm;fun_prop (disch:=positivity)
def cushion (v:Flight p) (ha:0<a):Lift v where
  f:=bend v a
  g:=shift v a
  slope _ hy:=slope v a hy
  bounded:=by
    let F:=fun y=>max |(1+y)*bend v a y| |(1+y)*shift v a y|
    have hc:ContinuousOn F (Larch.Dent.arc a):=by
      intro y hy
      have ht:=(half_pos ha).trans_le hy.1
      have he:ContinuousAt (bend v a) y:=(slope v a ht).continuousAt
      have hg:=calm v a ht
      unfold F;apply ContinuousAt.continuousWithinAt;fun_prop
    obtain ⟨M,hM⟩:=isCompact_Icc.bddAbove_image hc
    refine ⟨max M 0,fun y _=>?_⟩
    by_cases e:y∈Larch.Dent.arc a
    · exact max_le_iff.mp ((hM ⟨_,e,rfl⟩).trans (le_max_left _ _))
    simp [(quiet v ha e).1,(quiet v ha e).2]
theorem bill (v:Flight p) (ha:0<a) (hy:0<y):(cushion v ha).act 0 y=amount v a y:=by
  simp only [cushion,Lift.act,Dune.Course.signal,RV,QV,Prod.fst_zero,Prod.snd_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_div]
  unfold shift
  rw [show Flight.run p (v.tangent y) y=Yew.speed v y from rfl,div_mul_cancel₀ _ (show Yew.speed v y≠0 from (v.run_pos hy).ne')];ring
end Chambers.Skies.Median.Haven.Poplar