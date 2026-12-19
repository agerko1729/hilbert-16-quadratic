import AscendDuneWoolThread261
import AscendDuneWoolMax261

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

def sky (p:Params) (q:ℝ):Params:=⟨q,shellC p q,1,0,0⟩
def carpet (p:Params):Set Plane:=Shelf.strip p ×ˢ Icc 0 (1/2)
def map (p:Params) (k:ℝ) (z:Plane):=link (sky p z.1) k z.2
def price (p:Params) (z:Plane):=(-3-(1-z.2)*idx (sky p z.1))*(sky p z.1).θ/Shelf.scale (sky p z.1) z.2
def paid (p:Params) (k:ℝ):=∀z∈carpet p,3*(-(sky p z.1).θ)≤weight (sky p z.1) k z.2
def fee (p:Params) (x b:ℝ):=(b-(1-x)*idx p*p.θ)/Shelf.scale p x
theorem sky_ok (h:Sun p) (ht:p.θ<0) (hx:x∈Shelf.strip p):Sun (sky p x)∧(sky p x).θ<0:=by
  have hq:0<x:=(by norm_num:(0:ℝ)<1/3).trans_le hx.1
  have hw:LargerSide (sky p x):=Shelf.angle_same (h.large ht) hx zero_lt_one
    (gap_swivel (m:=0) hq (hx.2.trans_lt h.right))
  have he:0<(sky p x).k:=sub_pos.mpr hw.right
  have hv:=hw.theta
  unfold Params.θ at hv
  have hh:=hw.left
  refine ⟨⟨hw.pos,hw.left,hw.right,?_,hw.contrast⟩,hw.theta⟩
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hv
theorem sky_same (h:Sun p):(sky p p.q).C=p.C:=by
  change shellC p p.q=p.C
  have hi:=h.left
  have hj:=h.k_pos
  unfold shellC angularGap
  unfold Params.k at hj;field_simp;ring
theorem carpet_compact (p:Params):IsCompact (carpet p):=isCompact_Icc.prod isCompact_Icc

theorem smooth (h:Sun p) (ht:p.θ<0) (hz:z∈carpet p):
    ContinuousAt (price p) z ∧ ContinuousAt (fun w=>weight (sky p w.1) k w.2) z ∧
    ContinuousAt (fun w=>codeP (map p k w)) z ∧ ContinuousAt (fun w:Plane=>(sky p w.1).θ) z:=by
  obtain ⟨hh,hθ⟩:=sky_ok h ht hz.1
  have hv:=((room_id hh z.2).trans_gt (mul_pos hh.k_pos (sub_pos.mpr (hz.2.2.trans_lt (half_ok hh hz.1.1).2))))
  have hq:0<z.1:=hh.left
  have hk:0<1-z.1:=hh.k_pos
  have hT:0<1+2*z.1:=hh.bank
  have hC:ContinuousAt (fun w:Plane=>(sky p w.1).C) z:=by
    simp only [sky,shellC];fun_prop (disch:=positivity)
  have hQ:ContinuousAt (fun w:Plane=>(sky p w.1).q) z:=continuousAt_fst
  have hA:ContinuousAt (fun w:Plane=>(sky p w.1).θ) z:=by
    unfold Params.θ Params.k;fun_prop (disch:=dsimp [sky];positivity)
  have hI:ContinuousAt (fun w:Plane=>idx (sky p w.1)) z:=by
    unfold FourCycles.One.index Params.k;fun_prop (disch:=dsimp [sky];positivity)
  have hS:ContinuousAt (fun w:Plane=>Shelf.scale (sky p w.1) w.2) z:=by
    have hr:ContinuousAt (fun w:Plane=>room (sky p w.1) w.2) z:=by unfold room Params.k;fun_prop
    unfold Shelf.scale Params.k;fun_prop (disch:=first | exact hv.ne' | exact hk.ne')
  have h₀:=Shelf.scale_pos (sky p z.1) z.2
  have hW:ContinuousAt (fun w:Plane=>weight (sky p w.1) k w.2) z:=by unfold weight;fun_prop
  refine ⟨?_,hW,?_,hA⟩
  · unfold price;fun_prop (disch:=positivity)
  simp only [map,link,thread,recorded,chart,Params.t]
  fun_prop (disch:=dsimp [sky];positivity)
theorem fee_eq (p:Params) (x b:ℝ):weight p (fee p x b) x=b:=by
  rw [weight,fee,div_mul_cancel₀ _ (Shelf.scale_pos ..).ne',sub_add_cancel]
theorem cover (h:Sun p) (ht:p.θ<0) (hq:1/3≤p.q):
    ∃H:ℝ,∀x∈Icc 0 (1/2:ℝ),∀b≥H,paid p (fee (sky p p.q) x b):=by
  have hu z (hz:z∈carpet p):=(smooth (k:=0) h ht hz).1
  obtain ⟨K,hK⟩:=((carpet_compact p).image_of_continuousOn (fun _ hz=>(hu _ hz).continuousWithinAt)).bddAbove
  obtain ⟨H,hH⟩:=((carpet_compact p).image_of_continuousOn
    (fun _ hz=>(smooth (k:=K) h ht hz).2.1.continuousWithinAt)).bddAbove
  refine ⟨H,fun x hx b hb z hz=>?_⟩
  have ha:(p.q,x)∈carpet p:=⟨⟨hq,le_rfl⟩,hx⟩
  have hw:weight (sky p p.q) K x≤b:=(hH (mem_image_of_mem _ ha)).trans hb
  have hg:K≤fee (sky p p.q) x b:=by
    rw [fee,le_div_iff₀ (Shelf.scale_pos ..)]
    unfold weight at hw;linarith only [hw]
  have he:price p z≤fee (sky p p.q) x b:=(hK (mem_image_of_mem _ hz)).trans hg
  unfold price at he
  rw [div_le_iff₀ (Shelf.scale_pos ..)] at he
  unfold weight;linarith only [he]
end Wool
end Arch

end Chambers.Ascend.Dune
