import JettyPeek261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Jetty
open FourCycles Saddle Restoration Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
variable {p:Params} {m:Plane} {x y L I J:ℝ}
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower)
open ChamberWeakWall (Wall)
variable {v:Site} {z:Space}
namespace Dock
open Vale (Pin)
open Vale.Germ (tuned)
open Sct.Jump.Fade (cap canvas)
variable (h:Dock p) {a:Site→Plane} (ha:Pin p (Ascend.vertex p) a)
  (H:Signed (field (model p)) (Ascend.vertex p))
open Sct.Jump.Fade.Patch (Key floor rod bias gain Quarter Border)
def pairData (w:Observation):ℝ×Site:=(w.1,w.2.1)
def ratio (w:Observation):=Vale.depth w.2.1/w.1^2
def trim (a:Site→Plane) (w:Observation):=max (-|tuned a H (pairData w)|) (min 0 (ratio w))
def read (a:Site→Plane) (w:Observation):Key:=(axis w.2.1,(w.1,trim H a w),tuned a H (pairData w)+trim H a w)
include h ha
theorem tends_read:Tendsto (read H a) (𝓝 (initial p)) (𝓝 (point p)):=by
  have hv:Tendsto pairData (𝓝 (initial p)) (𝓝 (0,code p)):=continuousAt_fst.prodMk continuousAt_snd.fst
  have ht:Tendsto (fun w=>tuned a H (pairData w)) (𝓝 (initial p)) (𝓝 0):=by
    rw [←h.tuned_zero ha H];exact (Vale.Germ.tuned_reg h.mark ha).continuousAt.tendsto.comp hv
  have hl:Tendsto (fun w=> -|tuned a H (pairData w)|) (𝓝 (initial p)) (𝓝 0):=by simpa using ht.abs.neg
  have hh:Tendsto (trim H a) (𝓝 (initial p)) (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun _=>le_max_left ..)
      (fun w=>max_le (neg_nonpos.mpr (abs_nonneg _)) (min_le_left ..))
  have hu:=ht.add hh
  rw [zero_add] at hu
  have hz:ContinuousAt (fun w:Observation=>Sct.Jump.Fade.axis w.2.1) (initial p):=by
    unfold Sct.Jump.Fade.axis;fun_prop
  exact hz.tendsto.prodMk_nhds ((continuousAt_fst.tendsto.prodMk_nhds hh).prodMk_nhds hu)
theorem accurate:∀ᶠ w in 𝓝 (initial p),Shoots w→trim H a w=ratio w ∧ read H a w∈Quarter:=by
  have hv:Tendsto pairData (𝓝 (initial p)) (𝓝 (0,code p)):=continuousAt_fst.prodMk continuousAt_snd.fst
  have hu:Tendsto (fun w:Observation=>w.2) (𝓝 (initial p)) (𝓝 (code p,Ascend.vertex p)):=continuousAt_snd
  filter_upwards [hv.eventually (Vale.Germ.formula h.mark ha H h.strength h.first),hu.eventually ha.only]
    with w hr he hw
  obtain ⟨he₀,hd,hx,hh⟩:=hw
  obtain ⟨hS,hg⟩:=hr hx
  have he:=he he₀
  rw [←he] at hh
  change 0<δ (Basin.form (pairData w).2) (a (pairData w).2) (pairData w).1 at hh
  rw [hg] at hh
  have hb:ratio w<0:=div_neg_of_neg_of_pos hd (sq_pos_of_pos hx)
  have hsum:0<Vale.depth w.2.1+w.1^2*tuned a H (pairData w):=pos_of_mul_pos_right hh (mul_pos hx hS).le
  have h₀: -tuned a H (pairData w)<ratio w:=(lt_div_iff₀ (sq_pos_of_pos hx)).mpr (by linarith only [hsum])
  have ht:trim H a w=ratio w:=by
    rw [trim,min_eq_right hb.le,max_eq_right ((neg_le_neg (le_abs_self _)).trans h₀.le)]
  refine ⟨ht,hx,ht.trans_lt hb,?_⟩
  change 0<tuned a H (pairData w)+trim H a w
  rw [ht];linarith only [h₀]
end Dock
end Chambers.Jetty