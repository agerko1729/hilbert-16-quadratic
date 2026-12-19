import SkiesHavenFalls261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
namespace Deck
variable (v:Deck) (t:ℝ)
def lower:Deck where
  K:=1+(v.K-1)/(1+t^2)
  q:=v.q
  s:=v.s
  k:=lt_add_of_pos_right _ (div_pos (sub_pos.mpr v.k) (by positivity))
  tilt:=v.tilt
  narrow:=by
    apply lt_of_le_of_lt _ v.narrow
    apply mul_le_mul_of_nonneg_right _ v.tilt.le
    have he:=div_le_self (sub_pos.mpr v.k).le (show 1≤1+t^2 by linarith only [sq_nonneg t])
    linarith only [he]
  hs:=v.hs
theorem back_lower:v.lower 0=v:=by simp [lower]
def adjust:=v.C/v.B^2-(v.lower t).C/(v.lower t).B^2
theorem adjust_zero:v.adjust 0=0:=by rw [adjust,back_lower,sub_self]
theorem adjust_reg:AnalyticAt ℝ v.adjust t:=by
  have hb:(v.lower t).B^2≠0:=pow_ne_zero _ (v.lower t).negative.ne
  apply ContDiffAt.analyticAt
  unfold adjust
  apply ContDiffAt.sub contDiffAt_const
  refine ContDiffAt.div (f:=fun s:ℝ=>(v.lower s).C) (g:=fun s:ℝ=>(v.lower s).B^2) ?_ ?_ hb <;> simp only [C,B,lower] <;>fun_prop (disch:=positivity)
theorem lower_cont:Flow (v.lower) (fun _=>code p) t:=by
  refine ⟨?_,continuousAt_const,continuousAt_const,continuousAt_const⟩
  simp only [lower];fun_prop (disch:=positivity)
theorem adjust_pos (ht:0<t):0<v.adjust t:=by
  let u:=v.lower t
  have hk:u.K<v.K:=by
    have he:=div_lt_self (sub_pos.mpr v.k) (show 1<1+t^2 by linarith only [sq_pos_of_pos ht])
    change 1+_<v.K;linarith only [he]
  have he:u.largePole<v.largePole:=by
    unfold largePole
    simp only [neg_div,←div_neg]
    rw [div_lt_div_iff₀ (neg_pos.mpr u.negative) (neg_pos.mpr v.negative)]
    unfold B
    rw [show u.q=v.q from rfl]
    linarith only [hk]
  have hu:=u.pole_high
  have ha:=u.pole_exact
  rw [show u.q=v.q from rfl] at hu ha
  have hs:0<(1-v.q)*(v.largePole+u.largePole)-1:=by linarith only [v.pole_high,hu]
  unfold adjust
  change 0<v.C/v.B^2-u.C/u.B^2
  linarith only [ha,v.pole_exact,mul_pos (sub_pos.mpr he) hs]
end Deck

def slip (z:Patch) (t:ℝ):Patch:=((z.1.1,z.1.2-t),z.2.1,z.2.2.1+z.2.1*t,z.2.2.2)
theorem slip_zero (z:Patch):slip z 0=z:=by simp [slip]
theorem slip_depth (z:Patch) (t:ℝ):Vale.depth (slip z t)=Vale.depth z:=by
  simp only [Vale.depth,slip,height,Ascend.ceiling,Basin.form,Ascend.base,Params.t];ring
def gain (p:Params):=p.q*p.A+p.k*((1+p.A)^2-1)
theorem gain_pos (h:Mark p) (hq:0<p.q):0<gain p:=by
  have ha:=h.toArea.pos
  exact add_pos (mul_pos hq ha) (mul_pos h.k_pos (by nlinarith only [ha,sq_nonneg p.A]))
theorem slip_grade (z:Patch) (t:ℝ):grade (form (slip z t))=grade (form z)-gain (form z)*t:=by
  simp only [grade,slip,gain,Shelf.red,Shelf.power,Basin.form,Params.θ,Params.k,Params.t];ring
theorem slip_side {z:Patch} (h:Quay (form z)) (ht:0<x):side (form (slip z x)) false:=by
  obtain ⟨s,hs,hv⟩:=h.opens
  refine ⟨s,hs,?new⟩
  have he:well (form (slip z x)) s=well (form z) s-x*s^3*((form z).A+s):=by
    simp only [well,slip,Basin.form,FourCycles.Confinement.c₁,FourCycles.Confinement.c₂,Params.t];ring
  rw [he];exact (sub_le_self _ (mul_nonneg (mul_nonneg ht.le (pow_nonneg hs.1 _)) (add_nonneg h.A.le hs.1))).trans_lt hv
end Chambers.Skies.Median.Haven