import AscendBasinTall261

/-! The exterior test cannot disappear at a clear
limit of saturated returns. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles Confinement One.Stable
open Bautin (model)
variable {p : Params} {m : Plane} {I J : ℝ}

structure Tests (p : Params) (m : Plane) (I J : ℝ) : Prop where
  index : Index p
  pos : 0<p.A
  beta : 0≤p.β
  zero : p.field.eval m=0
  upper : 0<m.2
  sink : p.field.trace m<0
  det : 0<p.field.det m
  clear : Area p → Clear p
  ij : I<J
  posI : 0<I
  up : 0<δ p m I
  down : δ p m J<0

def TailTest (p : Params) (m : Plane) (I J : ℝ) :=
  ∃ L R,L<I ∧ J<R ∧ (∀ x∈Icc L R,HasRay p.field m x) ∧ 0<δ p m R

theorem tall.test (h : tall p m J) (hI : 0<I) (hj : I<J) : TailTest p m I J := by
  obtain ⟨hu,_,ht,s,hs⟩ := h
  obtain ⟨L,R,hL,hl,hr,_,_,hh⟩ := sink_window s.high ht hI (hj.trans hs).le
  exact ⟨L,R,hl,hs.trans hr,fun x hx => hh _ ⟨hL.trans_le hx.1,hx.2⟩,
    outside s hu ht hr (fun x hx => hh _ ⟨s.high.ray.pos.trans_le hx.1,hx.2⟩)⟩

theorem TailTest.make (h : TailTest p m I J) (w : Tests p m I J) : tall p m J := by
  obtain ⟨L,R,hL,hR,hh,hr⟩ := h
  exact assemble w.index w.pos w.beta w.zero w.upper w.sink w.clear w.ij hR
    (fun r h => hh _ ⟨hL.le.trans h.1,h.2⟩) w.up w.down hr

theorem TailTest.keep {ι : Type*} {l : Filter ι} {q : ι → Params} {a : ι → Plane} {i j : ι → ℝ}
    (h : TailTest p m I J) (he : p.field.eval m=0) (hh : I<J)
    (hn : Tendsto (fun i => (model (q i),a i)) l (𝓝 (model p,m)))
    (hi : Tendsto i l (𝓝 I)) (hj : Tendsto j l (𝓝 J)) :
    ∀ᶠ n in l,TailTest (q n) (a n) (i n) (j n) := by
  obtain ⟨L,R,hL,hR,ht,hr⟩ := h
  have hu := (relay hn he (ht R ⟨(hL.trans (hh.trans hR)).le,le_rfl⟩) tendsto_const_nhds).1
  filter_upwards [hold_band hn he ht,hu.eventually (Ioi_mem_nhds hr),
    hi.eventually (Ioi_mem_nhds hL),hj.eventually (Iio_mem_nhds hR)] with n ht hr hL hR
  exact ⟨L,R,hL,hR,ht,hr⟩

theorem tall.closed {ι : Type*} {l : Ultrafilter ι} {q : ι → Params} {a : ι → Plane} {j : ι → ℝ}
    (w : Tests p m I J) (h : Area p) (hn : Tendsto (fun i => (model (q i),a i)) l (𝓝 (model p,m)))
    (hj : Tendsto j l (𝓝 J)) (ht : ∀ n,tall (q n) (a n) (j n)) : tall p m J := by
  choose t hs using fun n => (ht n).2.2.2
  obtain ⟨r,hr,hx⟩ := basin_limit_ray hn.fst_nhds hn.snd_nhds h w.det w.zero w.upper (w.clear h)
    (fun n => (t n).high)
  have hy := hx.resolve_left (fun hh => w.sink.ne hh.2)
  have hx : J<r := (le_of_tendsto_of_tendsto hj hr (Eventually.of_forall fun n => (hs n).le)).lt_of_ne
    (fun e => w.down.ne (e.symm ▸ sub_eq_zero.mpr hy.fix))
  obtain ⟨L,R,hL,hl,hR,_,hd,hh⟩ := sink_window hy w.sink w.posI (w.ij.trans hx).le
  have hg : ∀ u∈Icc L R,HasRay p.field m u := fun _ hv => hh _ ⟨hL.trans_le hv.1,hv.2⟩
  have hu := outer_test hn t (fun n => (ht n).2.2.1) (fun n => (ht n).1) hr w.zero (hl.trans (w.ij.trans hx)) hR hg hd
  exact (show TailTest p m I J from ⟨L,R,hl,hx.trans hR,hg,hu⟩).make w

end Chambers.Ascend.Basin