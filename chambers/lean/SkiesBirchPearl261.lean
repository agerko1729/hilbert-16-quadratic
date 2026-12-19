import SkiesBirchLights261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Birch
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
variable {a:Price} {P:Params→Prop} {i:ℝ}
def pearl (p:Params) (i y:ℝ) (z:Zone×ℝ):Zone:=
  (Vale.forward (-wind p i) z.1.1 z.2,z.1.2+z.2*slide p y)
@[simp] theorem shell (p:Params) (i y:ℝ) (z:Zone):pearl p i y (z,0)=z:=by simp [pearl]
theorem pearl_reg (p:Params) (i y:ℝ) (z:Zone×ℝ):ContDiffAt ℝ 1 (pearl p i y) z:=by
  unfold pearl;simp only [Vale.forward,Basin.form];fun_prop
theorem fee_reg (h:Cool p) (hy:0<y):ContDiffAt ℝ 1 (fun z:Zone=>fee (form z.1) z.2) (code p,y):=
  (moss_reg h.toRest.toSun hy).div (((width_reg (code p)).comp (code p,y) contDiffAt_fst).pow 6) (pow_pos h.broad _).ne'
theorem dues_reg (h:Cool p):ContDiffAt ℝ 1 (fun z:Patch=>dues (form z)) (code p):=by
  have hk:1-(code p).1.1≠0:=h.k_pos.ne'
  have ht:1+2*(code p).1.1≠0:=h.bank.ne'
  have hg:ContDiffAt ℝ 1 (fun z:Patch=>grade (form z)) (code p):=by
    simp only [grade,Shelf.power,Shelf.red,Params.θ,Params.t,Params.k,Basin.form]
    fun_prop (disch:=positivity)
  exact hg.div ((width_reg _).pow 6) (pow_pos h.broad _).ne'
theorem lower (h:Cool p) (hi:0< i) (hy:i<y) (hz:y<1) (hg:grade p<0) (hm:moss p y<0):
    ∀ᶠ z in 𝓝 ((code p,y),(0:ℝ)),0<z.2→
    fee (form (pearl p i y z).1) (pearl p i y z).2<fee (form z.1.1) z.1.2 ∧
    (5≤Focused.strength (form (pearl p i y z).1)→dues (form (pearl p i y z).1)<dues (form z.1.1)):=by
  let b:=((code p,y),(0:ℝ))
  let F:=pearl p i y
  have hv:ContDiffAt ℝ 1 F b:=pearl_reg p i y b
  have he:F b=(code p,y):=shell ..
  have ha:=fee_reg h (hi.trans hy)
  rw [←he] at ha
  have ha:=Duets.OneEach.Glow.less (ha.comp b hv) (fee_D h hi.le hy hz hg hm)
  rcases lt_or_ge (Focused.strength p) 5 with hw|hw
  · have hk:ContinuousAt (fun z=>Focused.strength (form (F z).1)) b:=by
      have hh:=hv.continuousAt;unfold Focused.strength Basin.form;fun_prop
    filter_upwards [ha,hk.eventually_lt_const (show Focused.strength (form (F b).1)<5 by rw [he];exact hw)] with z hz hh hs
    exact ⟨by simpa only [comp_apply,F,shell] using hz hs,fun hl=>(hh.not_ge hl).elim⟩
  have hb:=dues_reg h
  rw [←show (F b).1=code p from congrArg Prod.fst he] at hb
  have hr:ContDiffAt ℝ 1 (fun z=>dues (form (F z).1)) b:=ContDiffAt.comp (f:=fun z=>(F z).1) (g:=fun w:Patch=>dues (form w)) b hb hv.fst
  have hb:=Duets.OneEach.Glow.less hr (dues_D h hi.le (hy.trans hz) hg hw)
  filter_upwards [ha,hb] with z hz hh hs
  exact ⟨by simpa only [comp_apply,F,shell] using hz hs,fun _=>by simpa only [comp_apply,F,shell] using hh hs⟩
end Chambers.Skies.Median.Haven.Birch