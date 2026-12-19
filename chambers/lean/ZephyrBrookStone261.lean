import ZephyrGlenHome261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

namespace Brook
open Stream.Rill
variable {t:ℝ} {i:Plane} {B:ℝ}
def X (p:Params) (a:ℝ):=p.k*a-1-p.q
def Wall (p:Params):=∀y∈Ico (-1:ℝ) 0,Stream.P p y<p.β
structure Deep (p:Params):Prop extends Sun p where
  height:5≤Focused.strength p
  short:p.q<1/3
  angle:0<p.θ
theorem Deep.tall (h:Deep p):2<p.A:=by
  have he:=h.height
  unfold Focused.strength at he
  have hq:0<1+2*p.q:=by linarith only [h.left]
  by_contra! hn
  linarith only [he,h.short,mul_le_mul_of_nonneg_left hn hq.le]
theorem Deep.limit (h:Deep p):0<X p p.A:=by
  have he:=mul_lt_mul_of_pos_left h.tall h.toSun.k_pos
  unfold X Params.k at *
  linarith only [he,h.short]
theorem tall (h:Sun p) (hx:0<X p p.A):1<p.A:=by
  unfold X Params.k at hx
  linarith only [hx,h.left,mul_pos h.left h.pos]
theorem front (h:Sun p) (ha:1<p.A) (hy:0<y):Stream.P p y<0:=by
  unfold Stream.P Rock.L
  have hp:=h.left
  have hw:(1+p.q)*(1-p.A)*y-p.q*p.A<0:=sub_neg.mpr
    ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr ha)) hy).trans (mul_pos hp h.pos))
  exact mul_neg_of_pos_of_neg (by positivity) (add_neg_of_neg_of_nonpos h.down
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hw.le) (sq_nonneg y)))
theorem rear (h:Sun p) (hx:0<X p p.A) (hy:y< -1) (hs:0<Stream.P p y):Rock.K p y<0:=by
  have hn:y<0:=by linarith only [hy]
  have hz:1+y<0:=by linarith only [hy]
  have hL:Rock.L p y<0:=neg_of_mul_pos_right hs hz.le
  have hu:=tall h hx
  have hq:=h.left
  have hp:(1+p.q)*(p.A-1)*y+2*p.q*p.A<0:=by
    unfold X Params.k at hx
    linarith only [hx,mul_lt_mul_of_pos_left hy (show 0<(1+p.q)*(p.A-1) by positivity)]
  have hH:0≤Rock.H p y:=div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hp.le)
    (by linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hn.le])
  exact add_neg_of_neg_of_nonpos hL (mul_nonpos_of_nonpos_of_nonneg hz.le hH)
theorem good (h:Sun p) (hw:p.α=0) (hp:0<p.β) (hx:0<X p p.A) (hj:Wall p):Good p:=by
  refine ⟨h,?_,hp,h.rear⟩
  intro z hz
  obtain ⟨hn,_,hv,hd,_⟩:=station h ((evalu ..).trans hz)
  rw [←determinant,hd,Stream.rise h hn,hw]
  rw [force' h hn,total,Stream.Rill.H,Stream.start h,hw] at hv
  simp only [neg_zero,zero_mul,zero_add,add_zero,mul_eq_zero,sub_eq_zero] at hv
  rcases hv with he|he
  · rw [←he];have hr:=front h (tall h hx) h.pos
    apply mul_pos_of_neg_of_neg (neg_neg_of_pos h.pos)
    linarith only [hr,hp]
  have hs:0<Stream.P p z.2:=he ▸ hp
  have hy:z.2<0:=hn.lt_or_gt.resolve_right fun e=>(front h (tall h hx) e).not_ge hs.le
  have hk:z.2< -1:=lt_of_not_ge fun hg=>(hj z.2 ⟨hg,hy⟩).ne he.symm
  have hK:=rear h hx hk hs
  apply mul_pos (neg_pos.mpr hy)
  linarith only [he,mul_pos_of_neg_of_neg (sub_neg.mpr (hy.trans h.pos)) hK]

end Brook

end Zephyr
end Chambers.Ascend.Dune
