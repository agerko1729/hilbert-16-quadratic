import AscendDuneGraphChoice261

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
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}
namespace Stream.Graph
open Bautin.Sky (Lee off dip res)
variable {t l s:ℝ}
local notation "dip" => Bautin.Sky.dip

def N (c:Params) := 2*c.q^2*dip c
def Z (u:Flight c) (y:ℝ) := k c*y*r u y+y^2*rD u y-N c
def E (u:Flight c) (y:ℝ) := w c-y-2*c.q*r u y+y*rD u y+j c/y
theorem Wide.npos (h:Wide c):0<N c:=by have :=h.a;have :=h.left;unfold N;positivity
theorem floor (u:Flight c) (h:Wide c) (hy:0<y):0≤Z u y+N c ∧ c.q*dip c≤Q u y:=by
  have hq:=h.left
  have ho:0<off c:=div_pos h.wm (by positivity)
  have hp:=ho.trans_le (valley u h.toRest hy)
  have hv:=nonneg u h.toRest hy
  have hk:=h.bit
  constructor
  · unfold Z;rw [sub_add_cancel];positivity
  rw [run_eq];exact le_add_of_nonneg_left (mul_nonneg hy.le hp.le)
theorem gain (u:Flight c) (h:Wide c):∃a b,0<a ∧ 0<b ∧ ∀y,0<y→b≤Z u y+a*E u y:=by
  obtain ⟨t,l,d,ht,htl,hlw,hL,hd,hj,hg⟩:=pivot u h
  let a:=k c*t/(2*c.q)
  have hq:=h.left
  have hk:=h.bit
  have hw:=h.wm
  have ha:0<a:=by unfold a;positivity
  have he:2*c.q*a=k c*t:=mul_div_cancel₀ _ (by positivity)
  have hf:k c*r u t=a*(1+d):=by
    apply mul_left_cancel₀ (a:=2*c.q) (by positivity)
    linear_combination (k c)*hg - (1+d)*he
  let M:=w c+2*d*l-(1+d)*t
  let b:=a*M-N c
  have hb:0<b:=by
    apply sub_pos.mpr
    rcases le_total ((1+d)*t) (d*l) with hh|hh
    · have he':l=w c:=hL.resolve_left (fun e=>by rw [e] at hh;linarith only [hh,ht])
      have hv:(1+d)*w c≤M:=by unfold M;rw [he'] at hh ⊢;linarith only [hh]
      have hr:=mul_le_mul_of_nonneg_left (valley u h.toRest ht) (mul_pos hk hw).le
      have hp:=congrArg (fun v=>v*w c) hf
      unfold N
      linarith only [hr,h.gt,hp,mul_le_mul_of_nonneg_left hv ha.le]
    have hv:j c≤t*M:=by
      unfold M
      linarith only [hj,mul_nonneg (sub_nonneg.mpr htl) (sub_nonneg.mpr hh),
        mul_nonneg (sub_nonneg.mpr hlw) ht.le]
    apply (mul_lt_mul_iff_right₀ (show 0<2*c.q by positivity)).mp
    unfold N
    linarith only [h.it,mul_le_mul_of_nonneg_left hv hk.le,congrArg (fun v=>v*M) he]
  refine ⟨a,b,ha,hb,fun y hy=>?_⟩
  have hh:0≤(y-t)*(r u y-r u t):=by
    rcases le_total y t with hh|hh
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) (sub_nonpos.mpr (monotone u h.toRest hy ht hh))
    exact mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (monotone u h.toRest ht hy hh))
  have hu:2*d*l-d*y≤j c/y:=by
    rw [le_div_iff₀ hy]
    linarith only [hj,mul_nonneg hd.le (sq_nonneg (y-l))]
  have hn:=nonneg u h.toRest hy
  unfold Z E b M
  linarith only [mul_nonneg hk.le hh,congrArg (fun v=>v*(y-t)) hf,congrArg (fun v=>v*r u y) he,
    mul_le_mul_of_nonneg_left hu ha.le,show 0≤(y^2+a*y)*rD u y by positivity]
end Stream.Graph

end Chambers.Ascend.Dune
