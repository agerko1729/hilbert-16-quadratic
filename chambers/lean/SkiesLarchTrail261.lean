import SkiesLarchFalling261
import SkiesLarchLevy261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Vale (wind)
open Bautin.Sky.Press (V stroke)
open Bautin.Sky.Press.Larch (Falls)
variable {d:Base} {i:ℝ}
theorem smaller (h:Bank p) (i:ℝ):(-wind p i).1<0:=by
  rw [Prod.fst_neg,Vale.wind_A]
  exact neg_neg_of_pos (div_pos h.broad (add_pos zero_lt_one h.pos))
theorem edge_fall (h:Bank p) (hi:0< i) (hg:0<grade p):Falls p (-wind p i):=by
  have ha:=h.pos
  have hp:0<Vale.press p i:=div_pos hg (by positivity)
  have he:stroke p (-wind p i)=1:=by
    change - -(V p).1/(V p).1=1
    rw [neg_neg,div_self (Bautin.Sky.Press.Larch.stem h).ne]
  have ht:(-wind p i).2.2=(V p).2.2-Vale.press p i*i:=by
    simp only [Prod.snd_neg,wind,Shelf.rate,Vale.press];field_simp;ring
  rw [Falls,he,ht]
  exact ⟨by change -(-p.direction.e+Vale.press p i)<1*p.direction.e;linarith,by linarith [mul_pos hp hi]⟩
theorem falls_near (h:Bank p) (hg:Falls p d):∀ᶠw in 𝓝 (code p,d),Falls (form w.1) w.2:=by
  let x:=(code p,d)
  have ha:0<x.1.2.1:=h.pos
  have hb:1+2*x.1.1.1≠0:=h.bank.ne'
  have hr:ContinuousAt (fun w:Patch×Base=>V (form w.1)) x:=by
    simp only [V,FourCycles.Variation.b₀,FourCycles.Variation.lam,Params.direction,Params.k,Params.t,Basin.form]
    fun_prop (disch:=positivity)
  have he:ContinuousAt (fun w:Patch×Base=>stroke (form w.1) w.2) x:=
    continuousAt_snd.fst.div hr.fst (Bautin.Sky.Press.Larch.stem h).ne
  exact (continuousAt_snd.snd.fst.eventually_lt (he.mul hr.snd.fst) hg.1).and
    (continuousAt_snd.snd.snd.eventually_lt (he.mul hr.snd.snd) hg.2)
theorem trail (w:Patch) (t:ℝ) (hd:d.1≠0):
    Dune.Course.Track (fun x=>form (Vale.forward d w x)) (Vale.drive d (Vale.forward d w t)) 1 t:=by
  have h:=hasDerivAt_id' t
  refine ⟨fun _=>rfl,fun _=>rfl,hd,zero_lt_one,?_,?_,?_⟩
  · exact (h.mul_const d.1).const_add w.2.1
  · exact (h.mul_const d.2.1).const_add w.2.2.1
  apply ((h.fun_mul (((h.mul_const d.1).mul_const (w.1.2*d.1+d.2.1)).const_add
    ((2*w.1.2*w.2.1+w.2.2.1)*d.1+w.2.1*d.2.1))).const_sub w.2.2.2).congr_deriv
  simp only [Vale.drive,Vale.forward,Basin.form];ring
def Swept (F:ℝ→Patch) (s:ℝ):=∃d,Falls (form (F s)) d∧Dune.Course.Track (form∘F) d 1 s
theorem track (h:Bank p) (hi:0< i) (hg:0<grade p):
    ∀ᶠw in 𝓝 (code p,(0:ℝ)),Swept (Vale.forward (-wind p i) w.1) w.2:=by
  let d:= -wind p i
  let F:=fun w:Patch×ℝ=>(Vale.forward d w.1 w.2,Vale.drive d (Vale.forward d w.1 w.2))
  have hc:Continuous F:=by unfold F;simp only [Vale.drive,Vale.forward,Basin.form];fun_prop
  have he:F (code p,0)=(code p,d):=by simp [F,d,Vale.drive_eq (Vale.Larch.tangent h i).neg]
  have hs:=falls_near h (edge_fall h hi hg)
  rw [←he] at hs
  filter_upwards [hc.continuousAt.eventually hs] with w hw using ⟨_,hw,trail _ _ (smaller h i).ne⟩
end Chambers.Skies.Median.Haven.Larch