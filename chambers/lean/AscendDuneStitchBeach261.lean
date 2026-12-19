import AscendDuneStitchMax261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

namespace Stitch
open Ends (Border)
local notation "bp"=>Ascend.base
local notation "turn"=>Channel.turn
local notation "duration"=>Channel.duration
variable {i :ℝ}

variable {j:ℝ}
theorem retract (h:Border n f p (vertex p) x i j) (hs:0≤Ascend.score p) (a:Rest p):x=0:=by
  rcases h.limit with ⟨he,_⟩|he
  · exact he
  exact ((terminal_falls a h.side.theta hs x he).ne (h.curvature he).1).elim
theorem seed (h:Border n f p (vertex p) 0 i j) (a:Rest p):Hopf.first (model p) (vertex p)=0:=by
  by_contra! hf
  let m:=vertex p
  let D:=Hopf.first (model p) m
  have ht:tr (model p) m=0:=(trace ..).symm.trans a.weak
  have hv:0<det (model p) m:=(determinant ..).symm.trans_gt a.positive
  have hz:Chambers.vel (model p) m=0:=(evalu ..).symm.trans a.zero
  obtain ⟨R,hR,hc⟩:=Chambers.Hopf.cubic hz ht hv hf
  obtain ⟨δ,hδ,hH⟩:=shrinks (Chambers.Hopf.zeroTrace ht hv) hR
  have hM:Tendsto (fun n=>launch (h.z n) (h.r n)) atTop (𝓝 m):=by
    have ha:Continuous (fun z:Plane×ℝ=>launch z.1 z.2):=by unfold launch;fun_prop
    simpa only [Function.comp_def,show launch (vertex p) 0=vertex p by simp [launch],m] using ha.continuousAt.tendsto.comp (h.mark_lim.prodMk_nhds h.ray_lim)
  let F:=fun n=>model (fit p (h.v n))
  have hu:Tendsto F atTop (𝓝 (model p)):= (fit_cont p).continuousAt.tendsto.comp h.field_lim
  have hh:=hu.prodMk_nhds h.mark_lim
  obtain ⟨n,hK,hA,hV⟩:=((hh.eventually (hc 1 zero_lt_one)).and
    ((((Chambers.Hopf.params.tendsto _).comp hh).eventually hH).and (hM.eventually (Metric.ball_mem_nhds _ hδ)))).exists
  have hx:Cross (fit p (h.v n)) (h.z n) (h.r n):=(h.data n).edge
  have he:range hx.L.z∈Chambers.Hopf.small (F n) (h.z n) R:=by
    simp only [Function.comp_apply,F,model_field,Flow.field_coefficients] at hA
    unfold Chambers.Hopf.small F;rw [model_field]
    exact ⟨hx.periodic,hA (horiz _) hx.zero _ hx.periodic hx.surrounds ⟨_,hx.launch_mem,hV⟩⟩
  have ht:0<tr (F n) (h.z n):=(trace ..).symm.trans_gt (h.data n).hot
  obtain ⟨hP,hN⟩:=hK ((evalu ..).symm.trans hx.zero)
  rcases lt_or_gt_of_ne hf with hs|hs
  · obtain ⟨G,hG,_,hg⟩:=hN (mul_neg_of_pos_of_neg ht hs)
    rw [hg,mem_singleton_iff] at he
    simp only [F,model_field,←he] at hG
    exact Linen.slope_ne hx hG.2 (h.data n).flat
  rw [hP (mul_pos ht hs)] at he
  exact he

theorem last_end (h:Rest p) (ht:p.θ<0) (h₅:Focused.strength p=5)
    (hs:Hopf.first (model p) (vertex p)=0) (ho:¬obstacle p) (hg:Good p):¬circuit (model p):=by
  have hp:=h.toSun.large ht
  have hr:largeRadius p≤p.A:=by
    have hq:=hp.left
    change 2*(1+2*((1-p.q)/p.q))/(3+(1-p.q)/p.q)≤_
    rw [show 3+(1-p.q)/p.q=(1+2*p.q)/p.q by field_simp;ring]
    apply (div_le_iff₀ (by positivity)).mpr
    field_simp
    unfold Focused.strength at h₅;linarith only [h₅]
  have hS:Ascend.score p=0:=by
    have he:=h.first;rw [hs,mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left h.pos.ne'
  have he:=soft h ht (.inr ((FourCycles.One.threshold_eq h.range h.left h.k_pos).mpr hr)) hS.le
  intro hc
  have hB:Nonempty (Flight p.flipped):=(hp.circuit_emits hg.pure hc).resolve_left he
  obtain ⟨c,hw,hP⟩:=Focused.restore ⟨Arch.rest h ht,h.positive⟩ hs h₅
  exact ho ⟨c,hw,(gap_form hw).symm.trans (congrArg angularGap hP),by rwa [hP]⟩

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
