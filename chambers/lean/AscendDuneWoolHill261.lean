import AscendDuneWoolPlain261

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

namespace Wool

theorem grade_reg (h:Sun p) (ht:p.θ<0) (hz:z∈carpet p) (ha:0<z.2):
    ContinuousAt (fun w=>Ascend.score (map p k w)) z:=by
  obtain ⟨_,hw,_,hθ⟩:=smooth (k:=k) h ht hz
  obtain ⟨hS,he⟩:=sky_ok h ht hz.1
  let H:=fun w:Plane=>(w.1*w.2-(1-w.1))*weight (sky p w.1) k w.2+(1-w.1)*(1+w.2)^2*(sky p w.1).θ
  have hH:ContinuousAt H z:=by unfold H;fun_prop
  have hC:ContinuousAt (fun w:Plane=>(sky p w.1).C) z:=by
    have hx:0<z.1:=hS.left
    have hv:0<1-z.1:=hS.k_pos
    simp only [sky,shellC];fun_prop (disch:=positivity)
  have hX:ContinuousAt (fun w:Plane=>1+4*(1-w.1)*(sky p w.1).C) z:=by fun_prop
  apply hH.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually_mem (Ioi_mem_nhds ha),
    continuousAt_fst.eventually_mem (Ioo_mem_nhds hS.left hS.right),
    hC.eventually_mem (Iio_mem_nhds hS.down),hX.eventually_mem (Ioi_mem_nhds hS.gap)] with w ha hq hC hv
  have hg:Sun (sky p w.1):=⟨zero_lt_one,hq.1,hq.2,hC,hv⟩
  have he:(map p k w).β=weight (sky p w.1) k w.2:=(zeros hg ha).2
  unfold Ascend.score;rw [he];rfl
theorem limit_runs (h:Sun p) (ht:p.θ<0) (hk:paid p k) (hz:z∈closure (plain f p k)) (hg:Good (map p k z)):
    Runs f (map p k z):=by
  have hv:=plain_sub hz
  have hA:0<z.2:=hg.pos
  obtain ⟨hu,hh⟩:=sky_ok h ht hv.1
  have he:(map p k z).α=0:=(zeros hu hA).1
  let c:=map p k z
  have hr:=hg.rest he
  obtain ⟨w,hw,hW⟩:=mem_closure_iff_seq_limit.mp hz
  have hs:=((smooth (k:=k) h ht hv).2.2.1.tendsto.comp hW)
  have hc:Touch 1 false f (codeP c):=by
    intro hn
    obtain ⟨n,hn⟩:=(hs.eventually (eventually_eventually_nhds.mpr hn)).exists
    exact (hw n).2.2.1.1.touch hn
  have hd:Ascend.score c<0:=by
    have h₀:Ascend.score c≤0:=le_of_tendsto ((grade_reg (k:=k) h ht hv hA).tendsto.comp hW)
      (Eventually.of_forall fun n=>(hw n).2.2.1.2.le)
    refine h₀.lt_of_ne ?_
    intro hn
    have hq:1/3<c.q:=by
      have hi:=tall hg.toSun hh hg.away hn.ge
      change (1-z.1)/z.1<z.2 at hi
      have hi:=(div_lt_iff₀ (show 0<z.1 from hu.left)).mp hi
      change 1/3<z.1
      have hQ:0≤z.1:=hu.left.le
      linarith only [hi,mul_le_mul_of_nonneg_right hv.2.2 hQ]
    have hu:Side c:=⟨hq,hv.2.2.trans_lt (half_ok hu hv.1.1).1⟩
    have hk:Rest (param (codeP c)):=by simpa using hr
    have hP:=cup_near hk (by simpa) (by simpa)
    obtain ⟨n,hN⟩:=(hs.eventually hP).exists
    simp only [Function.comp_apply,Shelf.recover] at hN
    have hb:Runs f (map p k (w n)):=(hw n).2.2.1
    obtain ⟨r,hr,hS,hD⟩:=hN hb.1.toWeak.rest
    exact hD.not_ge (basement hb.1.toGood hb.1.pole hb.2 hb.1.touch hr hS)
  exact ⟨⟨⟨hg,hh,he,fun x=>(hg.toSun.emits hg.pure x).elim (dark hr hg hh hd hc)
    (rear hr hh (paid.quiet h ht hk hv hA))⟩,hc⟩,hd⟩
end Wool
end Arch

end Chambers.Ascend.Dune
