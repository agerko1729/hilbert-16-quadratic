import AscendLeastSide261
import AscendNegativeAxis261

/-! All triples of negative leading degree, including ties and
vanishing mixed coefficients, reach a reversed least-index sink. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Bautin (Lane model)
open Offset (Raw)
open FourCycles (Params)
variable {x : U} {m : Plane}

theorem least_model {p : Raw} (hq : -(1/2)<p.q) (hk : p.q<0) (hs : 0<(Tests.chart p).score)
    (hN : 0<p.N) (hz : (p.make,m)∈fired) (hy : 0<m.2) (hj : JoinedIn U x.val (reflect p.make)) :
    ∃ (z : Params) (a : Plane), LeastSide z ∧ Nonempty (Stack z a) ∧
      JoinedIn U x.val (-(model z)) := by
  obtain ⟨w⟩ := Tests.roots hN
  have ht : 0<tr p.make m := by simpa using hz.1.2
  obtain ⟨s⟩ := strong_model w hy hz.1.1 ht.ne' hz.2.2
  have hp : LeastSide w.params := ⟨div_pos w.hr w.hs,hq,hk,least_strict w hq hk hs⟩
  have hs := (s.least_sink hp).1
  rw [Tests.Roots.scalar] at hs
  rw [←field_trace,Tests.spec] at ht
  have hb := neg_of_mul_neg_left hs ht.le
  exact ⟨_,_,hp,⟨s⟩,hj.trans (reversed_model w hb hz.2.1)⟩

theorem least_frame (hz : (x.val,m)∈Lane) (ha : leadingTag x.val= -2) :
    ∃ (z : Params) (a : Plane), LeastSide z ∧ Nonempty (Stack z a) ∧
      JoinedIn U x.val (-(model z)) := by
  obtain ⟨p,a,h,hy,hj,hq,hk,hs⟩ := least_down hz ha
  obtain ⟨c,ht,hv,hu⟩ := least_c h hq hk hs
  let w := varyC p a c
  have hc : Continuous (fun b : ℝ => (Tests.chart (adjust w a b)).score) := by
    dsimp [FourCycles.Perko.Chart.score,Tests.chart,adjust]
    fun_prop
  have hs' : 0<(Tests.chart (adjust w a w.B)).score := by rwa [adjust_eq]
  obtain ⟨b,hb,hsc,hs,ht⟩ := mixed_b hv (hc.continuousAt.eventually_mem (Ioi_mem_nhds hs'))
  let z := adjust w a b
  have hN := raw_least (p:=z) hq hk hsc hb (no_flat hs) hy hs.2.2
  exact least_model (p:=z) hq hk hsc hN hs hy (hj.trans (reflected_path _ (hu.trans ht)))

end Chambers.Ascend
