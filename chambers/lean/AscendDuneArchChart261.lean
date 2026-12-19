import AscendDuneArchGap261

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

variable {a b:ℝ}
def chart (c:Params) (a b:ℝ): Shelf.Site:=((c.q,c.C),a,(c.C+(1+c.q)*c.t^2)*(1-a)-b,0)
def point (c:Params) (a b:ℝ):=param (chart c a b)
@[simp] theorem recorded (c:Params) (a b:ℝ):codeP (point c a b)=chart c a b:=Shelf.record _
theorem sun (h:Sun c) (ha:0<a) : Sun (point c a b):=⟨ha,h.left,h.right,h.down,h.gap⟩
theorem zeros (h:Sun c) (ha:0<a) : (point c a b).α=0 ∧ (point c a b).β=b:=by
  have hu:=sun (b:=b) h ha
  have hh:(point c a b).α=0:=by
    unfold Params.α
    rw [height_eq hu.range,point,Shelf.height_form];simp [chart]
  refine ⟨hh,?_⟩
  have he:=(point c a b).interpolate_e hu.pos hu.bank.ne'
  rw [hh,sub_zero] at he
  exact sub_right_inj.mp he.symm
theorem origin (h:Rest c):chart c c.A c.β=codeP c:=by
  have hu:=c.interpolate_e h.toSun.pos h.bank.ne'
  rw [h.pole,sub_zero] at hu
  have hz:Ascend.height c (Ascend.base c)=0:=(height_eq h.range).symm.trans h.flat
  rw [chart,←hu,Shelf.code,hz]
theorem self (h:Rest c):point c c.A c.β=c:=by simp [point,origin h]
theorem lane (h:Sun c) (ha:0<a) (hb:0<b) (ht:c.θ<0):Channel.Lane (point c a b):=
  ⟨sun h ha,ht,(zeros h ha).1.le,(zeros h ha).2.trans_gt hb⟩
theorem ramp (h:Good c) (hp:c.α=0) (hy:y∈Icc (-1) c.A) (hn:y≠0):Stream.P c y<c.β:=by
  let hr:=h.rest hp
  rcases hy.2.eq_or_lt with rfl|hv
  · have hh:=hr.positive
    rw [(station h.toSun hr.zero).2.2.2.1] at hh
    have hd:FourCycles.Confinement.slope c c.A<0:=neg_of_mul_pos_right hh (neg_nonpos.mpr h.pos.le)
    rw [Stream.rise h.toSun h.pos.ne',hp] at hd
    linarith only [hd]
  have he:0<c.R y:=by
    rcases hn.lt_or_gt with hm|hm
    · have hh:0<c.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.away
      exact hy.1.eq_or_lt.elim (fun e=>e ▸ hh) (fun hx=>Dune.rise h.pure hm hx hh.le)
    exact lt_of_not_ge fun he=>(fall h.pure hm hv he).ne hr.flat
  rw [Stream.force h.toSun hn,hp,zero_mul,sub_zero] at he
  exact sub_neg.mp (neg_of_mul_pos_right he (sub_nonpos.mpr hv.le))
theorem bank (h:Channel.Lane c) (hp:c.α=0) (hh:∀y∈Icc (-1) c.A,y≠0→Stream.P c y<c.β):
    Good c:=by
  have hf {y:ℝ} (hy:y∈Ico (-1) c.A) (hn:y≠0):0<c.R y:=by
    rw [Stream.force h.toSun hn,hp,zero_mul,sub_zero]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr hy.2) (sub_neg.mpr (hh _ (Ico_subset_Icc_self hy) hn))
  refine h.bay ⟨fun _ hy hv=>hf ⟨by linarith,hv⟩ hy.ne',fun _=>?_⟩ (fun _ hl hv=>hf ⟨hl,hv.trans h.pos⟩ hv.ne)
  rw [Stream.rise h.toSun h.pos.ne',hp,sub_self,zero_mul,add_zero,sub_zero]
  exact sub_neg.mpr (hh _ ⟨by linarith only [h.pos],le_rfl⟩ h.pos.ne')
theorem above (h:Good c) (hp:c.α=0) (ht:c.θ<0) (hb:c.β≤b):Good (point c c.A b):=by
  apply bank (lane h.toSun h.pos (h.away.trans_le hb) ht) (zeros h.toSun h.pos).1
  intro y hy hn
  rw [(zeros h.toSun h.pos).2]
  exact (ramp h hp hy hn).trans_le hb
end Arch
end Chambers.Ascend.Dune
