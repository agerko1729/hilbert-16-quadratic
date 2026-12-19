import SkiesLarchSink261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Yew
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {A B y:ℝ}

open Bautin.Sky (off)
variable {X c:ℝ→ℝ} {s t:ℝ}
theorem scalar (hc:ContinuousOn c (Icc A B)) (h:∀t∈Icc A B,HasDerivAt X (X t*c t) t)
    (hs:s∈Icc A B) (ht:t∈Icc A B) (hp:0<X s):0<X t:=by
  let a:=fun z=>max A (min B z)
  have ha:Continuous a:=by unfold a;fun_prop
  have hu(z):a z∈Icc A B:=⟨le_max_left _ _,max_le (hs.1.trans hs.2) (min_le_left _ _)⟩
  have ha:Continuous (c∘a):=hc.comp_continuous ha hu
  let Y:=fun t=>Real.exp (-(∫z in (0:ℝ)..t,(c∘a) z))*X t
  have he(t)(ht:t∈Icc A B):HasDerivAt Y 0 t:=by
    have hd:=intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t) ha.stronglyMeasurable.stronglyMeasurableAtFilter (ha.continuousAt (x:=t))
    apply (hd.neg.exp.fun_mul (h t ht)).congr_deriv
    rw [show (c∘a) t=c t by simp [a,min_eq_right ht.2,max_eq_right ht.1]]
    ring
  have hi:‖Y t-Y s‖≤0*‖t-s‖:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx=>(he x hx).hasDerivWithinAt) (by simp) (convex_Icc _ _) hs ht
  have hv:Y t=Y s:=by simpa [sub_eq_zero] using hi
  exact pos_of_mul_pos_right (hv.symm ▸ (show 0<Y s from mul_pos (Real.exp_pos _) hp)) (Real.exp_pos _).le

def speed (v:Flight p) (y:ℝ):=Flight.run p (v.tangent y) y
theorem lift (v:Flight p) (h:Regular m p D u) (hu:u.2=base p) (hz:D u=0)
    (ht:t∈Icc 0 (m.time u)):(p.field.eval (m.run u t)).2 < speed v (m.run u t).2:=by
  let z:=m.run u
  let y:=fun t=>(z t).2
  let X:=v.span∘z
  let c:=fun t=>(1+p.q)*(z t).1+v.term (y t)*y t+(1-p.A+p.q*off p)
  have hzD(t)(ht:t∈Icc 0 (m.time u)):HasDerivAt z (p.field.eval (z t)) t:=by
    have hh:=h.solution ht;rw [hu,original] at hh;exact hh
  have hy(t)(ht:t∈Icc 0 (m.time u)):0<y t:=h.upper t ht
  have hc:ContinuousOn c (Icc 0 (m.time u)):=by
    intro t ht;apply ContinuousAt.continuousWithinAt
    have hd:ContinuousAt z t:=(hzD _ ht).continuousAt
    have he:ContinuousAt y t:=hd.snd
    have hg:ContinuousAt v.term (y t):=by
      have hu:=(v.tangent_rate (hy _ ht)).continuousAt
      have hv:=v.ratioTerm_cont (hy _ ht)
      unfold Flight.term;fun_prop
    unfold c;fun_prop
  have hX(t)(ht:t∈Icc 0 (m.time u)):HasDerivAt X (X t*c t) t:=by
    have hh:=hzD _ ht
    have hd:HasDerivAt y (p.field.eval (z t)).2 t:=hh.snd
    have he:=((v.tangent_rate (hy _ ht)).comp t hd).fun_mul (hd.pow 2)
    have hf:=((hasDerivAt_const t (off p)).fun_sub hh.fst).fun_mul hh.snd
    apply ((he.fun_add hf).sub_const _).congr_deriv
    have hu:=v.cofactor (z t) (hy _ ht)
    rw [←evalu] at hu
    dsimp only [comp_apply,X,c,y,Pi.pow_apply]
    have hj:(z t).2≠0:=(hy _ ht).ne'
    field_simp;linear_combination hu
  have ha:y 0=y (m.time u):=congrArg Prod.snd ((h.closed hz).symm)
  obtain ⟨r,hr,hr'⟩:=exists_hasDerivAt_eq_zero (f:=y) (f':=fun t=>(p.field.eval (z t)).2) h.period_pos
    (fun t ht=>(hzD t ht).continuousAt.snd.continuousWithinAt) ha (fun t ht=>(hzD t (Ioo_subset_Icc_self ht)).snd)
  have hp:0<X r:=by
    unfold X;rw [comp_apply,v.span_run,←evalu,hr',sub_zero]
    exact v.run_pos (hy _ (Ioo_subset_Icc_self hr))
  have hv:=scalar hc hX (Ioo_subset_Icc_self hr) ht hp
  rw [show X t=v.span (z t) from rfl,v.span_run,←evalu] at hv
  exact sub_pos.mp hv
end Chambers.Skies.Median.Haven.Yew