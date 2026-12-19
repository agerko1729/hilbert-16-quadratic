import SkiesJuniperImpulse261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Juniper
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.Variation (κ b₀)
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight)
open Ascend.Joint
open Ascend.Motion (col)
open Bautin.Sky.Press (V)
open FourCycles
open Yew (pull mass)
variable {m:Maps} {p:Params} {D:Point→ℝ} {u:Point} {x y d e:ℝ}

variable {t:ℝ}


open Holly (Span)

open Cypress (cost normW worth value Fails Signal par surplus vector Critical regular_fit)
variable {z:Signal} {a b L H:ℝ}

def endpt (m:Maps) (p:Params) (_D:Point→ℝ) (u:Point) (d e a:ℝ):=
  normW m p u (m.time u)*(a+cost m p u d e 0-cost m p u d e (m.time u))
structure Profile (m:Maps) (p:Params) (D:Point→ℝ) (u:Point) (d e:ℝ) where
  X:ℝ→ℝ
  mono:MonotoneOn X (Icc 0 (m.time u))
  smooth:∀t∈Icc 0 (m.time u), DifferentiableAt ℝ X t
  stop:X (m.time u)=endpt m p D u d e (X 0)
  bill:∀t∈Icc 0 (m.time u),0<worth m p u d e t (X t)
  rate:∀t∈Icc 0 (m.time u),(p.field.eval (m.run u t)).2<0→worth m p u d e t (X t)≤deriv X t
theorem failure (v:Flight p) (h:Regular m p D u) (hp:Span p) (hk:0<κ p)
    (hu:u.2=base p) (hz:(m.run u 0).2=(m.run u (m.time u)).2) (hh:Fails v m u d e):Nonempty (Profile m p D u d e):=by
  obtain ⟨b,hD,hM⟩:=hh
  let F:=p.field
  let g:=Variation.B p
  let q:=pull p d e
  let z:=m.run u
  let w:=m.weight p u
  let X:=fun t=>w t*(κ p*b (z t).2-(wedge (F.eval (z t)) (m.column u q t)+
    wedge (F.eval (z t)) (z t)/(1+p.A)+g.eval (z t)))
  have hd(t)(ht:t∈Icc 0 (m.time u)):HasDerivAt X (w t*κ p*mass p (b (z t).2) (z t).2*
      (1-(F.eval (z t)).2/Yew.speed v (z t).2)) t:=by
    have dc := h.columnD ht q
    have hs := h.solution ht
    have hw := h.weightD ht
    rw [hu,original] at dc hs hw
    have hh' : HasDerivAt z (Retention.jac F (z t) (z t)+(F.eval (z t)-Retention.jac F (z t) (z t))) t :=
      hs.congr_deriv (by dsimp [F,z];abel)
    have ha := Retention.variation_rate F hs dc
    have hb := (Retention.variation_rate F hs hh').div_const (1+p.A)
    have hh : HasDerivAt (fun t => g.eval (z t)) (g.dx (z t)*(F.eval (z t)).1+g.dy (z t)*(F.eval (z t)).2) t :=
      (Retention.field_rate ⟨g,g⟩ hs).fst
    have hy : HasDerivAt (fun t => (z t).2) (F.eval (z t)).2 t := hs.snd
    have hu:0<(z t).2:=h.upper t ht
    have hy:= (hD _ hu).comp t hy
    apply (hw.fun_mul ((hy.const_mul (κ p)).fun_sub ((ha.fun_add hb).fun_add hh))).congr_deriv
    have he:=impulse (d:=d) (e:=e) hp (z t)
    have hf:=action (d:=d) (e:=e) hp v (z t) hu (b (z t).2)
    dsimp only [w,z,q,F,g,Function.comp_apply] at he hf ⊢
    linear_combination -m.weight p u t*he + m.weight p u t*(κ p)*hf
  have hm:StrictMonoOn X (Icc 0 (m.time u)):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ha:=interior_subset ht
    rw [(hd t ha).deriv]
    exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) hk) (hM _ ha))
      (sub_pos.mpr ((div_lt_one (v.run_pos (h.upper _ ha))).mpr (lift v h hu hz ha)))

  have he(t)(ht:t∈Icc 0 (m.time u)):
      worth m p u d e t (X t)=w t*κ p*mass p (b (z t).2) (z t).2:=by
    simp only [worth,value h ht,cost,X,w,z,F,g,q,mass];ring
  refine ⟨⟨X,hm.monotoneOn,fun t ht=>(hd t ht).differentiableAt,?_,?_,?_⟩⟩
  · rw [endpt,value h (right_mem_Icc.mpr h.period_pos.le)]
    change w (m.time u)*(κ p*b (m.run u (m.time u)).2-cost m p u d e (m.time u))=
      w (m.time u)*(w 0*(κ p*b (m.run u 0).2-cost m p u d e 0)+cost m p u d e 0-cost m p u d e (m.time u))
    rw [←hz,show w 0=1 from Regular.weight_zero ..];ring
  · intro t ht;rw [he t ht];exact mul_pos (mul_pos (Real.exp_pos _) hk) (hM _ ht)
  intro t ht hs;rw [he t ht,(hd t ht).deriv]
  exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Real.exp_pos _).le hk.le) (hM _ ht).le)
    (sub_le_sub_left (show (F.eval (z t)).2/Yew.speed v (z t).2≤0 from
      (div_neg_of_neg_of_pos hs (v.run_pos (h.upper _ ht))).le) 1 |>.trans' (sub_zero 1).ge)

def last (m:Maps) (p:Params) (D:Point→ℝ) (z:Signal) (a:ℝ):=endpt m (par p z) D z.1 z.2.1 z.2.2 a
abbrev Shape (m:Maps) (p:Params) (D:Point→ℝ) (z:Signal):=Profile m (par p z) D z.1 z.2.1 z.2.2
end Chambers.Skies.Median.Haven.Juniper