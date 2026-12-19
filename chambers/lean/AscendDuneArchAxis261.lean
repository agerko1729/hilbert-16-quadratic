import AscendDuneArchPeak261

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

def depthW (p:Params):= -p.θ*p.k*(1+2*p.q)^2
theorem depth_bound (h:Sun p) (ht:p.θ<0):depthW p∈Ioo (0:ℝ) (1/4):=by
  have he:1-4*depthW p=(1+4*p.k*p.C)*(1+2*p.q)^2:=by
    have hq:=h.left
    have hk:=h.k_pos
    unfold depthW Params.θ
    field_simp;ring
  refine ⟨mul_pos (mul_pos (neg_pos.mpr ht) h.k_pos) (sq_pos_of_pos h.bank),?_⟩
  linarith only [he,mul_pos h.gap (sq_pos_of_pos h.bank)]
def axis (z q:ℝ):Params:=⟨q, -(q*(1+q)+z)/((1-q)*(1+2*q)^2),(1+q)/(1-q),0,0⟩
theorem axis_data (hz:a∈Ioo (0:ℝ) (1/4)) (hq:x∈Ioo (0:ℝ) 1):
    Sun (axis a x) ∧ (axis a x).θ<0 ∧ Shelf.room (axis a x) (axis a x).A=0:=by
  have hp:=hq.1
  have he:=sub_pos.mpr hq.2
  have hu:=hz.1
  let p:=axis a x
  have hg:1+4*p.k*p.C=(1-4*a)/(1+2*x)^2:=by
    simp only [p,axis,Params.k];field_simp;ring
  have ht:p.θ= -a/((1-x)*(1+2*x)^2):=by
    simp only [p,axis,Params.θ,Params.k];ring
  have hr:Shelf.room p p.A=0:=by simp only [p,axis,Shelf.room,Params.k];field_simp;ring
  change Sun p ∧ p.θ<0 ∧ _
  refine ⟨⟨div_pos (add_pos zero_lt_one hp) he,hp,hq.2,div_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity)) (by positivity),?_⟩,
    ht.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hu) (by positivity)),hr⟩
  rw [hg];exact div_pos (by linarith only [hz.2]) (by positivity)
theorem restore (h:Sun p): (axis (depthW p) p.q).C=p.C:=by
  have ha:=h.left
  have hk:0<1-p.q:=h.k_pos
  unfold axis depthW Params.θ Params.k;dsimp;field_simp;ring
def platform (z q b:ℝ):=point (axis z q) (axis z q).A (b*(-(axis z q).θ))
theorem platform_reg {w:ℝ→ℝ} (hw:ContinuousAt w x) (hq:x∈Ioo (0:ℝ) 1):
    ContinuousAt (fun x=>codeP (platform a x (w x))) x:=by
  have hu:=hq.1
  have he:=sub_pos.mpr hq.2
  simp only [platform,recorded,chart,axis,Params.θ,Params.k,Params.t]
  fun_prop (disch:=positivity)
theorem platform_data (hz:a∈Ioo (0:ℝ) (1/4)) (hq:x∈Ioo (0:ℝ) 1) (hb:0<b):
    let p:=platform a x b
    Channel.Lane p ∧ Good p ∧ p.α=0 ∧ Shelf.room p p.A=0 ∧ p.β=b*(-p.θ):=by
  let p:=axis a x
  obtain ⟨h,ht,he⟩:=axis_data hz hq
  have hv:Channel.Lane (platform a x b):=lane h h.pos (mul_pos hb (neg_pos.mpr ht)) ht
  have hu:1≤p.A:=(le_div_iff₀ h.k_pos).mpr (by change 1*(1-x)≤1+x;linarith [hq.1])
  exact ⟨hv,hv.bay (hv.front (Stream.wide hv.toSun hu)) (hv.rear he.ge),(zeros h h.pos).1,he,(zeros h h.pos).2⟩
end Arch
end Chambers.Ascend.Dune
