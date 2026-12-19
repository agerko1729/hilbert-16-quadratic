import HingeGust261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {x y r:ℝ}
variable {d t s k h:ℝ}
variable {R ε:ℝ} {P:ℝ→Coeff} {a b:Coeff}
open Skies.Median.Haven (Bare)
namespace Ore
variable {A B D W N:ℝ}
variable {e i j:ℝ} {u v:ℝ×ℝ}
open FourCycles.Focus.General (mode D4 D6 F4 F6 order)
open FourCycles.Confinement (HasRay LyapOrder)
open Rock.Reef.Lens (Little)
open Ascend.Basin.Peak (tail tail_le)
open Gust (Vec coeff raw power)
variable {p q:Vec} {G:Set Plane}

def Sheet (f:Coeff) (r:ℝ):=∀x∈Ioc 0 r, HasRay (field f) 0 x
theorem Sheet.drop (h:Sheet f r) (hx:x≤r):Sheet f x:=fun t ht=>h t ⟨ht.1,ht.2.trans hx⟩
theorem Sheet.near (h:Sheet f r) (ha:Land f) (ht:tr f 0=0):∀ᶠg in 𝓝 f,vel g 0=0→Sheet g r:=by
  obtain ⟨R,hR,hu⟩:=short ha.axis.zero ht ha.room.det
  have hh:Rays f 0 R r:=fun _ hx=>h _ ⟨hR.trans_le hx.1,hx.2⟩
  have he:ContinuousAt (fun g:Coeff=>(g,(0:Plane))) f:=by fun_prop
  filter_upwards [he.eventually hu,he.eventually (hh.near ha.axis.zero)] with g hu hh hg x hx
  exact (lt_or_ge x R).elim (fun hy=>hu hg x ⟨hx.1,hy⟩) (fun hy=>hh x ⟨hy,hx.2⟩)
theorem sheet (hl:Land f) (h:Low f x G):Sheet f x:=
  (on_rim h.orbit (hl.room.surround h.orbit) hl.axis.1 hl.axis.2.2).all h.hit.1.pos ((pegs _).mpr h.peg)
theorem Sheet.widen (h:Sheet f x) (ha:Land f) (hx:0<x):∃r,x<r ∧ Sheet f r:=by
  have hh:∀ᶠy in 𝓝 x,HasRay (field f) 0 y:=by
    have hc:ContinuousAt (fun t:ℝ=>((f,(0:Plane)),t)) x:=by fun_prop
    exact hc.eventually (Ascend.Basin.Vale.passes ha.axis.1.1 (h x ⟨hx,le_rfl⟩)).2
  obtain ⟨a,b,ht,hq⟩:=mem_nhds_iff_exists_Ioo_subset.mp hh
  obtain ⟨r,hr,hb⟩:=exists_between ht.2
  exact ⟨r,hr,fun t hw=>(le_total t x).elim (fun hv=>h t ⟨hw.1,hv⟩)
    (fun hv=>hq ⟨ht.1.trans_le hv,hw.2.trans_lt hb⟩)⟩
theorem plus (ht:tr f 0=0) (ha:Land f) (hf:0<Hopf.first f 0) (hr:0<r):∃y∈Ioo 0 r,0<gap f 0 y:=by
  have hn:0<D4 (mode (field f) 0):=pos_of_mul_pos_right hf (by norm_num)
  have hu:=Hopf.zeroTrace ht ha.room.det
  let P:=order hu (F4 _) hn.ne'
  have hv:0<P.c:=mul_pos (div_pos hu.wpos (pow_pos hu.wpos _)) hn
  obtain ⟨y,hy,hs⟩:=Hopf.stable_test P hu (mul_pos hv one_pos) hr
  have hi:=hs.self_of_nhds ha.axis.zero
  rw [mul_one] at hi
  exact ⟨y,hy,hi⟩
theorem fall (ha:Land f) (ht:tr f 0=0) (hf:0<Hopf.first f 0) (hb:Bare f 0 x):∃a,Fall f 0 a x:=by
  obtain ⟨a,hh,hp⟩:=plus ht ha hf hb.1
  exact ⟨a,hh.2,fun y hy=>hb.2.1 y ⟨hh.1.trans_le hy.1,hy.2⟩,hp,hb.2.2⟩
theorem green (ha:Land f) (ht:tr f 0=0) (hf:0<Hopf.first f 0)
    (hs:Sheet f r) (hx:0<x) (hr:x<r) (hu:gap f 0 x<0) (he:0<gap f 0 r):Pair f 0:=by
  obtain ⟨a,h⟩:=fall ha ht hf ⟨hx,hs.drop hr.le,hu⟩
  exact ⟨a,x,r,h,hr,fun t hh=>hs t ⟨hx.trans_le hh.1,hh.2⟩,he⟩

end Ore

end Chambers.Hinge
