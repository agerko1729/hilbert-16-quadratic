import AscendDuneSquare261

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

namespace Stream
variable {l t:ℝ}
def G (c:Params) (x:ℝ):=c.C*x^3+(E₁ c-D₁ c)*x+2*E₁ c
theorem G_id (hx:x≠0):G c x=x^3*Rock.K c x:=by
  unfold G;rw [expand' hx];field_simp
theorem upper_bound (h:Sun c) (hl:0<l) (hk:0≤Rock.K c l) (hy:0<y):
    P c y≤P c l+(y-l)*Rock.K c l :=by
  have he:=E_pos h
  have hh:0≤G c l:=by rw [G_id hl.ne'];positivity
  unfold G at hh
  have hv:0≤2*E₁ c+(E₁ c-D₁ c)*l:=by
    linarith only [hh,mul_neg_of_neg_of_pos h.down (pow_pos hl 3)]
  have hd:l^3*y^2*(P c l+(y-l)*Rock.K c l-P c y)=
      (l-y)^2*(E₁ c*l+y*(2*E₁ c+(E₁ c-D₁ c)*l)):=by
    rw [expand hy.ne',expand hl.ne',expand' hl.ne'];field_simp;ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hd.symm ▸ (show 0≤(l-y)^2*(E₁ c*l+y*(2*E₁ c+(E₁ c-D₁ c)*l)) by positivity)) (by positivity))

structure Divot (c:Params) (l:ℝ) : Prop where
  pos:0<l
  small:l<c.A
  value:0<c.R l
  balance:(c.A-l)^2*Rock.K c l=c.R c.A
theorem divot (h:Good c) (he:0<c.R c.A) : ∃l,Divot c l:=by
  let F:=fun x:ℝ=>(c.A-x)^2*G c x-c.R c.A*x^3
  have ha:=h.pos
  have hb:=E_pos h.toSun
  have h₀:0<F 0:=by simp [F,G];positivity
  have h₁:F c.A<0:=by simp [F];positivity
  have hc:Continuous F:=by unfold F G;fun_prop
  obtain ⟨l,hl,hv⟩:=intermediate_value_Icc' ha.le hc.continuousOn ⟨h₁.le,h₀.le⟩
  have hp:=hl.1.lt_of_ne (fun hh=>h₀.ne' (hh.symm ▸ hv))
  have hs:=hl.2.lt_of_ne (fun hh=>h₁.ne (hh ▸ hv))
  refine ⟨l,hp,hs,lt_of_not_ge (fun hn=>(Dune.fall h.pure hp hs hn).not_ge he.le),?_⟩
  unfold F at hv
  rw [G_id hp.ne'] at hv
  exact mul_right_cancel₀ (pow_ne_zero 3 hp.ne') (by linarith only [hv])
theorem Divot.shift (h:Divot c l) (t:ℝ):Divot (square c l t) l:=by
  refine ⟨h.pos,h.small,?_,?_⟩
  · simpa [impact] using h.value
  have he:Rock.K (square c l t) l=Rock.K c l-t:=by
    unfold Rock.K Rock.L Rock.H Params.t square;dsimp;ring
  change (c.A-l)^2*Rock.K (square c l t) l=(square c l t).R c.A
  rw [impact,he];linarith only [h.balance]
theorem Divot.entry (h:Divot c l) (hs:Course c):Entry c:=by
  have ha:=sub_pos.mpr h.small
  have hh:=hs.pos
  have hr:0≤c.R c.A:=by rw [start hs.toSun];exact mul_nonneg (neg_nonneg.mpr hs.trace) (by positivity)
  have hk:0≤Rock.K c l:=nonneg_of_mul_nonneg_right (h.balance.symm ▸ hr) (by positivity)
  have hb:0<c.α+c.β-P c l+(c.A-l)*Rock.K c l:=by
    have he:=h.value
    rw [force hs.toSun h.pos.ne'] at he
    have hv:=h.balance.trans (start hs.toSun)
    apply pos_of_mul_pos_right (a:=c.A-l) _ ha.le
    linarith only [he,hv]
  constructor
  · intro y hy hu
    have hv:=mul_le_mul_of_nonneg_left (upper_bound hs.toSun h.pos hk hy) (sub_pos.mpr hu).le
    rw [force hs.toSun hy.ne']
    linarith only [hv,h.balance,start hs.toSun,mul_pos (sub_pos.mpr hu) hb,mul_nonneg (sq_nonneg (y-l)) hk]
  intro he
  have hh':Rock.K c l=0:=(mul_eq_zero.mp (h.balance.trans he)).resolve_left (pow_ne_zero _ ha.ne')
  have hv:=upper_bound hs.toSun h.pos hk hs.pos
  rw [hh'] at hv hb
  exact hs.arrive (by linarith only [hb,hv,hs.trace]) he
end Stream

end Chambers.Ascend.Dune
