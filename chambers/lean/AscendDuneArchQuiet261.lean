import AscendDuneCourseEnds261
import AscendDuneChannelDeck261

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

def Quiet (p:Params):=3*(-p.θ)≤p.β
theorem rear (hw:Rest p) (ht:p.θ<0) (hd:Quiet p):¬Nonempty (Flight p.flipped):=by
  rintro ⟨u⟩
  let h:=hw.toSun.large ht
  let m := Bautin.Sky.slope u.b
  let c := 1+2*p.q
  let b := 1+p.q-p.k*c*m
  have hq := h.left
  have hk := sub_pos.mpr h.right
  have hc : 0<c := by unfold c;positivity
  obtain ⟨_,he,hi,_⟩ := u.north.shape hk u.good.endneg
  change p.k*m^2-m=p.C at he
  change 2*p.k*m<1 at hi
  have hl : 1/2<b := by
    have hx := mul_lt_mul_of_pos_right hi hc
    unfold b c at *
    linarith only [hx]
  have hn : b*(1-b)= -p.θ*p.k*c^2 := by
    unfold Params.θ b c
    rw [←he]
    unfold Params.k
    field_simp
    ring
  have hv : 0<1-b := pos_of_mul_pos_right
    (hn.trans_gt (mul_pos (mul_pos (neg_pos.mpr h.theta) hk) (sq_pos_of_pos hc))) (by linarith)
  obtain ⟨a,hb,hρ,hS⟩:=pole_roots h ((height_eq h.hp).symm.trans hw.flat) hw.away
  have hj := congrArg (fun v : Ascend.Base => v.2.2) (Ascend.lift_eq h.hp hb)
  change _-p.θ*a.ρ*a.S=p.j at hj
  have hr : p.k*c^2*res p m 0 = (1-b)*(b*a.ρ*a.S-(1+3*p.q)/(1+p.q)*p.A) := by
    rw [show (1-b)*(b*a.ρ*a.S-(1+3*p.q)/(1+p.q)*p.A)=b*(1-b)*a.ρ*a.S-
      (1-b)*((1+3*p.q)/(1+p.q)*p.A) by ring,hn]
    unfold res
    rw [←hj]
    simp only [off,Bautin.Sky.dip,g,b,c,Params.k]
    field_simp
    ring

  have hs:4≤a.S:=by
    rw [hS,secondRoot]
    have hf:3≤p.β/(-p.θ):=(le_div_iff₀ (neg_pos.mpr ht)).mpr hd
    linarith only [hf]
  have hU:0<res p m 0:=by
    rw [hρ] at hr
    apply pos_of_mul_pos_right (hr.trans_gt (mul_pos hv ?_)) (mul_nonneg hk.le (sq_nonneg _))
    have h₁:(1+3*p.q)/(1+p.q)<2:=(div_lt_iff₀ (by positivity)).mpr (by linarith [h.right])
    have h₂:2<b*a.S:=by linarith only [hl,mul_le_mul_of_nonneg_left hs (by linarith only [hl] : 0≤b)]
    linarith only [mul_lt_mul_of_pos_right (h₁.trans h₂) h.pos]
  have hB:p.k*c^2*(railB p m+p.β)=(1-p.A)*(1-b)*(2-b):=by
    rw [railB,p.interpolate_e h.pos h.hp.2.2.2,hw.pole,←he]
    unfold c b off Params.t Params.k;field_simp;ring
  have hh:railB p m<0:=by
    have he:0<2-b:=by linarith only [hv]
    have hv':(1-p.A)*(1-b)*(2-b)<3*b*(1-b):=by
      linarith only [mul_lt_mul_of_pos_right (show 2-b<3*b by linarith only [hl]) hv,
        mul_pos h.pos (mul_pos hv he)]
    have hak:0<p.k*c^2:=mul_pos hk (sq_pos_of_pos hc)
    have hz:=mul_le_mul_of_nonneg_left (show 3*(-p.θ)≤p.β from hd) hak.le
    exact neg_of_mul_neg_right (by linarith only [hz,hB,hv',hn]) hak.le
  rcases le_or_gt u.firstValue m with hu|hu
  · exact hU.not_ge (Bautin.Sky.front_cut h u hu)
  have hv:railB p.flipped m<0:=(u.west_sign hu).2
  rw [(Bautin.Sky.dual_rail h m).2] at hv
  exact hv.not_ge (div_nonneg (neg_nonneg.mpr hh.le) h.pos.le)
end Arch
end Chambers.Ascend.Dune
