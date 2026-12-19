import SkiesCypressFrame261
import SkiesCypressRoom261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Cypress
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

open Yew (action impulse lift speed)
def cost (m:Maps) (p:Params) (u:Point) (d e t:ℝ):=
  wedge (p.field.eval (m.run u t)) (m.column u (pull p d e) t)+
    wedge (p.field.eval (m.run u t)) (m.run u t)/(1+p.A)+(Variation.B p).eval (m.run u t)
def worth (m:Maps) (p:Params) (u:Point) (d e t a:ℝ):=
  let Y:=(m.run u t).2
  let w:=normW m p u t
  (1+Y)/Y*(w*κ p*Y^2-(Y-p.A)*(a+w*cost m p u d e t))
def endpt (m:Maps) (p:Params) (D:Point→ℝ) (u:Point) (d e a:ℝ):=
  normW m p u (m.time u)*(a+col D (pull p d e) u*m.normal p u)
structure Profile (m:Maps) (p:Params) (D:Point→ℝ) (u:Point) (d e:ℝ) where
  X:ℝ→ℝ
  mono:MonotoneOn X (Icc 0 (m.time u))
  smooth:∀t∈Icc 0 (m.time u), DifferentiableAt ℝ X t
  stop:X (m.time u)=endpt m p D u d e (X 0)
  bill:∀t∈Icc 0 (m.time u),0<worth m p u d e t (X t)
  rate:∀t∈Icc 0 (m.time u),(p.field.eval (m.run u t)).2<0→worth m p u d e t (X t)≤deriv X t
theorem failure (v:Flight p) (h:Regular m p D u) (hp:Area p) (hk:0<κ p)
    (hu:u.2=base p) (hz:D u=0) (hh:Fails v m u d e):Nonempty (Profile m p D u d e):=by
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
    have he:=Yew.impulse (d:=d) (e:=e) hp (z t)
    have hf:=Yew.action (d:=d) (e:=e) hp v (z t) hu (b (z t).2)
    dsimp only [w,z,q,F,g,Function.comp_apply] at he hf ⊢
    linear_combination -m.weight p u t*he + m.weight p u t*(κ p)*hf
  have hm:StrictMonoOn X (Icc 0 (m.time u)):=by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht=>(hd t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ha:=interior_subset ht
    rw [(hd t ha).deriv]
    exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) hk) (hM _ ha))
      (sub_pos.mpr ((div_lt_one (v.run_pos (h.upper _ ha))).mpr (Yew.lift v h hu hz ha)))

  have he(t)(ht:t∈Icc 0 (m.time u)):
      worth m p u d e t (X t)=w t*κ p*mass p (b (z t).2) (z t).2:=by
    simp only [worth,value h ht,cost,X,w,z,F,g,q,mass];ring
  refine ⟨⟨X,hm.monotoneOn,fun t ht=>(hd t ht).differentiableAt,?_,?_,?_⟩⟩
  · have h₀:m.run u 0=m.sec u:=h.start.self_of_nhds
    rw [endpt,value h (right_mem_Icc.mpr h.period_pos.le)]
    simp only [X,z,w,h.terminal hz q,h.closed hz,Regular.weight_zero,h₀,one_mul,Maps.normal,hu,original]
    dsimp [col,q,F,wedge];ring
  · intro t ht;rw [he t ht];exact mul_pos (mul_pos (Real.exp_pos _) hk) (hM _ ht)
  intro t ht hs;rw [he t ht,(hd t ht).deriv]
  exact le_mul_of_one_le_right (mul_nonneg (mul_nonneg (Real.exp_pos _).le hk.le) (hM _ ht).le)
    (sub_le_sub_left (show (F.eval (z t)).2/Yew.speed v (z t).2≤0 from
      (div_neg_of_neg_of_pos hs (v.run_pos (h.upper _ ht))).le) 1 |>.trans' (sub_zero 1).ge)
end Chambers.Skies.Median.Haven.Cypress