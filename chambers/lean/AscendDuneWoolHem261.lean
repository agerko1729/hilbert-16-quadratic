import AscendDuneWoolLoft261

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

theorem half_ok (h:Sun p) (hq:1/3≤p.q):1/2<largeRadius p ∧ 1/2<port p:=by
  rw [radius h,lt_div_iff₀ h.bank,port,lt_div_iff₀ h.k_pos]
  unfold Params.k;constructor <;> linarith only [hq,h.right]
theorem wide_open (h:Sun p) (hq:1/3≤p.q) (ht:p.θ<0) (hx:1/2≤x) (hy:x≤port p) (hl:0<y):
    Good (point p x y):=by
  let w:=point p x y
  have he:0<x:=by linarith
  have hu:Channel.Lane w:=lane h he hl ht
  have h₀:0≤lo w:=by
    change 0≤(1+p.q)*x-(1-p.q)
    linarith only [hq,mul_le_mul_of_nonneg_left hx (add_pos zero_lt_one h.left).le]
  have h₁:0≤hi w:=(room_id h x).trans_ge (mul_nonneg h.k_pos.le (sub_nonneg.mpr hy))
  exact hu.bay (hu.front h₀) (hu.rear h₁)
theorem short_bud (h:Bud f p) (he:Side p):
    ∃z:Plane,0<z.1∧z.1≤1/2∧p.β≤z.2∧Bud f (point p z.1 z.2):=by
  rcases le_or_gt p.A (1/2) with hh|hh
  · exact ⟨(p.A,p.β),h.1.1.pos,hh,le_rfl,by simpa [self h.1.1.toWeak.rest]⟩
  have hs:=h.1.1
  have hr:=he.2.trans (hierarchy hs.toSun he.1).2
  have hm:room p p.A≠0:=((room_id hs.toSun p.A).trans_gt (mul_pos hs.k_pos (sub_pos.mpr hr))).ne'
  have hu:∀x∈Icc (1/2:ℝ) p.A,p.β≤width p x:=by
    intro x hx
    rw [←initial hm]
    exact (width_falls hs.toSun (hs.angle.trans hs.away) hm).antitoneOn
      ⟨by linarith only [hx.1],hx.2.trans_lt hr⟩ ⟨hs.pos,hr⟩ hx.2
  exact ⟨(1/2,width p (1/2)),by norm_num,le_rfl,hu _ ⟨le_rfl,hh.le⟩,return_bud h he hh.le
    (fun x hx=>wide_open hs.toSun he.1.le hs.angle hx.1 (hx.2.trans hr.le) (hs.away.trans_le (hu _ hx)))⟩
def weight (p:Params) (k x:ℝ):=k*Shelf.scale p x+(1-x)*idx p*p.θ
def factor (p:Params) (k x:ℝ):= -squeeze (thread p (weight p k) x)
theorem weightD (h:Sun p) (ht:p.θ<0) (hx:x∈Ioo 0 (port p)):flowD p (weight p k) (factor p k) x:=by
  let c:=thread p (weight p k) x
  have hu:Sun c:=sun h hx.1
  have hr:0<room p x:=(room_id h _).trans_gt (mul_pos h.k_pos (sub_pos.mpr hx.2))
  have hw:HasDerivAt (Shelf.scale p) (-Shelf.scale p x/room p x) x:=
    Shelf.scaleD (hu.large ht) hr
  have ha:=((hasDerivAt_id' x).const_sub 1).mul_const (idx p) |>.mul_const p.θ
  apply ((hw.const_mul k).add ha).congr_deriv
  have he:c.β=weight p k x:=(zeros h hx.1).2
  have hh:factor p k x= -(((p.q*x-p.k)*weight p k x+p.k*(1+x)^2*p.θ)/(x*(1+x))):=by
    change -squeeze c=_
    unfold squeeze Ascend.score;rw [he];rfl
  rw [hh]
  unfold shapeD weight FourCycles.One.index
  have hA:=hx.1
  have hQ:=h.left
  field_simp
  unfold room Params.k;ring
end Wool
end Arch

end Chambers.Ascend.Dune
