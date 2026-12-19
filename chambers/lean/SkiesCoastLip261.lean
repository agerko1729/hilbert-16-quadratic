import SkiesCoastTravel261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Arc
open Chambers.Affine Trine Chart Wheel
open FourCycles (launch markRay Loop Surrounds)
variable {w:Data} {f:Coeff} (g:Arc w) (h:Wind w f) {v:Run f} {x y:ℝ} {G:Set Plane}
def cut:=g.wing true w.q.2-w.q.1
theorem step:g.floorY<w.q.2:=by rw [w.zenith];exact g.center
theorem core:w.q∈g.cup:=g.null_in g.step (by unfold Q;rw [←g.h.transverse,g.h.zn.2.1];rfl)
theorem tip:0<g.cut:=by simpa [D,cut,σ] using g.core.2 true
theorem tipD (x:ℝ):g.D true (launch w.q x)=g.cut-x:=by simp [D,σ,launch,cut];ring
theorem lowD (hx:0≤x):0<g.D false (launch w.q x):=by
  have ht:=g.core.2 false
  simp [D,σ,launch] at ht ⊢;linarith only [ht,hx]
theorem lip (hx:0≤x):launch w.q x∈g.cup↔x<g.cut:=by
  constructor
  · intro ht;exact sub_pos.mp ((ht.2 true).trans_eq (g.tipD x))
  intro ht
  exact ⟨by simpa [launch] using g.step,fun b=>by cases b;exact g.lowD hx;rw [g.tipD];exact sub_pos.mpr ht⟩
include h
theorem in_time (hx:0<x) (hy:x≤g.cut) (he:v.a 0=launch w.q x):∀t,0<t→v.a t∈g.cup:=by
  have ha:g.floorY<(v.a 0).2:=by simpa [he,launch] using g.step
  have hb:0<g.D false (v.a 0):=he.symm ▸ g.lowD hx.le
  have hh:∀ᶠ t in 𝓝[>] (0:ℝ),0<g.D true (v.a t):=by
    rcases hy.eq_or_lt with hi|hi
    · have ht:g.D true (v.a 0)=0:=by rw [he,g.tipD,hi,sub_self]
      have hd:=Run.dgap g v h true ha
      rw [ht,mul_zero,zero_add,he,Wind.launch_Q g.h] at hd
      have hr:0<σ true*(x*w.q.2):=mul_pos zero_lt_one (mul_pos hx (center_level g.h))
      exact Wind.after hd (mul_pos (v.pos _) (mul_pos h.pos hr)) ht
    have hg:0<g.D true (v.a 0):=he.symm ▸ ((g.lip hx.le).mpr hi).2 true
    exact (((g.cD true).comp v.cont).continuousAt.eventually_const_lt hg).filter_mono nhdsWithin_le_nhds
  have hc:∀ᶠ t in 𝓝[>] (0:ℝ),v.a t∈g.cup:=by
    filter_upwards [hh,(v.cont.snd.continuousAt.eventually_const_lt ha).filter_mono nhdsWithin_le_nhds,
      (((g.cD false).comp v.cont).continuousAt.eventually_const_lt hb).filter_mono nhdsWithin_le_nhds] with s hh ha hb
    exact ⟨ha,fun b=>by cases b <;>assumption⟩
  intro t ht
  obtain ⟨s,hs,hu⟩:=(hc.and (show ∀ᶠ s in 𝓝[>] (0:ℝ),s∈Ioo 0 t from Ioo_mem_nhdsGT ht)).exists
  exact Run.holds g v h hs hu.2.le
theorem inside (hr:(field f).PeriodicOrbit G) (hm:launch w.q x∈G) (hx:0<x):x<g.cut:=by
  obtain ⟨a,ha,_,⟨T,hT,hp⟩,rfl⟩:=hr
  let v:Run f:=⟨a,fun _=>1,fun _=>one_pos,fun t=>by rw [one_smul,←field_eval];exact ha t⟩
  obtain ⟨t,ht⟩:=hm
  have hi:g.floorY<(v.a t).2:=by change g.floorY<(a t).2;simpa [ht,launch] using g.step
  exact (g.lip hx.le).mp (Run.period g v h hT hp ⟨t,hi⟩ ⟨t,ht⟩)
theorem comes (hr:(field f).PeriodicOrbit G) (hs:Surrounds G w.q) (hm:launch w.q x∈G)
    (hx:0<x) (hy:x<y) (hb:y≤g.cut):
    ∃u,0<u ∧ u<g.cut ∧(field f).FirstHit (markRay w.q) (launch w.q y) (launch w.q u):=by
  obtain ⟨z,hz,hp,h₀⟩:=h.embark g.h (hx.trans hy)
  let v:=Run.of_sphere hz hp
  have hh:=g.in_time h (v:=v) (hx.trans hy) hb h₀
  obtain ⟨r,hR⟩:=Run.bounded g h v (hh 1 one_pos)
  have hj:∀ᶠ t in atTop,affine (z t)∈g.slab r:=(eventually_ge_atTop 1).mono hR
  have ht:Wind.Settled w z:=by
    intro a ha
    obtain ⟨he,hv,_⟩:=Wind.compact_end (g.slim r) hz hp hj ha
    exact ⟨he,(g.floor _).trans_le (g.reach hv).1,h.exterior g.h hr hs hm hx hz hp h₀ hy ha he⟩
  obtain ⟨t,u,ht,hu,he,hf⟩:=h.successor g.h hz ht hp (hx.trans hy) h₀
  exact ⟨u,hu,(g.lip hu.le).mp (he ▸ hh t ht),hf⟩
end Chambers.Skies.Median.Coast.Arc