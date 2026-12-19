import AscendDuneSway261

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
theorem q_bound (h:Land f c) (ht:0<c.θ) (hh:hi c<0):c.q<1/3:=by
  by_contra! he
  obtain ⟨a,_,m,z,k⟩:=h.hot ht
  have hv:(cool c a).k≤2/3:=by change 1-c.q≤2/3;linarith
  have hi:=(marked k.toSun (k.toGlass.alpha.1 k.signed).le k.good.away ht
    ((Saddle.regular_nest k.toSun.range k.up).matched (k.toGlass.mark (by decide))) (.inr hv)).1
  change 0<c.k-c.q*c.A at hi
  unfold Stream.hi at hh
  have h₁:=mul_pos h.toSun.k_pos hi
  have h₂:=mul_neg_of_pos_of_neg h.left hh
  unfold Params.k at h₁ h₂
  linarith only [h₁,h₂,he]
namespace Graph
local notation "dip" => Bautin.Sky.dip
def w (c:Params):=c.A-1
def j (c:Params):=(1+2*c.q)*dip c
def k (c:Params):=1-2*c.q
structure Wide (c:Params) : Prop extends Rest c where
  small:c.q<1/3
  large:hi c<0
theorem Wide.a (h:Wide c) : 0<dip c:=by
  have hq:=h.left
  have ha:=h.pos
  unfold Bautin.Sky.dip Bautin.Sky.g;positivity
theorem Wide.wm (h:Wide c) : 0<w c:=by
  apply sub_pos.mpr
  exact lt_of_not_ge (fun hn=>h.large.not_ge (tight h.toSun hn))
theorem Wide.bit (h:Wide c) : 0<k c:=by unfold k;linarith only [h.small]
theorem Wide.jpos (h:Wide c) : 0<j c:=mul_pos (by linarith only [h.left]) h.a
theorem Wide.it (h:Wide c):4*c.q^3*dip c<k c*j c:=by
  have hq:=h.left
  have hh:c.q^3<(1/3:ℝ)^3:=(pow_lt_pow_left₀ h.small hq.le (by decide))
  unfold k j
  have hi:4*c.q^3<(1-2*c.q)*(1+2*c.q):=by
    linarith only [hh,h.small,mul_pos (show 0<1-2*c.q from h.bit) hq]
  linarith only [mul_lt_mul_of_pos_right hi h.a]
theorem Wide.gt (h:Wide c) : 2*c.q^2*dip c<k c*w c*Bautin.Sky.off c:=by
  have hq:=h.left
  have he:=h.large
  have hh:c.q<k c*w c:=by
    apply (mul_lt_mul_iff_right₀ h.toSun.k_pos).mp
    have hv:=mul_neg_of_pos_of_neg h.bit he
    have hu:=mul_pos hq (show 0<1-3*c.q by linarith only [h.small])
    unfold hi Params.k k w at *
    linarith only [hv,hu]
  have ha:2*c.q*dip c<Bautin.Sky.off c:=by
    unfold Bautin.Sky.off Bautin.Sky.dip Bautin.Sky.g
    unfold hi Params.k at he
    field_simp
    linarith only [he]
  have hp:=h.a
  have hz:=mul_lt_mul_of_pos_left ha hq
  linarith only [hz,mul_lt_mul_of_pos_right hh ((show 0<2*c.q*dip c by positivity).trans ha)]
end Graph
end Stream

end Chambers.Ascend.Dune
