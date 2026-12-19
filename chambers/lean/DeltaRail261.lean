import DeltaUpstream261
import DeltaExcess261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
variable {a c d U M:ℝ}
@[simp] theorem rail_flip:rail (flip v) b s K y=rail v b s K y:=rfl
theorem rail_mul (L:ℝ):rail v b s (L*K) y=L*rail v b s K y:=by unfold rail;ring
theorem Bounds.low (h:Bounds v s U M a K) (he:0<e v) (hy:0<y) (hu:y≤U):
    e v≤rail v 0 s K y:=by
  have hp:1≤K*(U+1)^(-s):=by linarith only [h.top,h.size,sq_nonneg M]
  exact (le_mul_of_one_le_right he.le hp).trans (minimum he h.exp.1 h.positive (by simpa using hy) (by linarith))
structure Guide (v:Space) (s U M a K c d:ℝ) : Prop extends Bounds v s U M a K where
  side: -(a*d)≤lag v
  steep:∀ y≤(1:ℝ),2*c<edge v y
  near:∀ y,d*e v≤y → rail v 0 s K y<min a c
theorem Guide.get (h:Guide v s U M a K c d) (he:0<e v) (hd:0<d) (i:Wing v l u)
    (hy:y∈Icc l u) (hb:d*e v≤y):
    |i.X y-edge v y|≤rail v 0 s K y ∧ i.X y≤M+1 ∧ (y≤1 → c < i.X y):=by
  have hz:=h.toBounds.fits he i (b:=0) ⟨le_rfl,zero_le_one⟩ hd (by simpa using h.side)
    (fun z ht=>(lt_min_iff.mp (h.near z (by simpa using ht))).1) hy (by simpa using hb)
  have hg:=lt_min_iff.mp (hz.trans_lt (h.near y hb))
  have hm:=h.all.get ⟨(i.bot.trans_le hy.1).le,hy.2.trans (h.toBounds.cut he i).le⟩
  exact ⟨hz,by linarith only [(abs_lt.mp hg.1).2,(abs_lt.mp hm.2.2.2.2).2,h.tol.2],
    fun hx=>by linarith only [(abs_lt.mp hg.2).1,h.steep y hx]⟩
theorem Guide.below (h:Guide v s U M a K c d) (he:0<e v) (hd:0<d) (hc:0<c) (w:Ring v l u):
    l<d*e v:=by
  by_contra! ht
  have hi:0<w.i.X l:=hc.trans ((h.get he hd w.i ⟨le_rfl,(w.i.small.trans w.i.top).le⟩ ht).2.2 w.i.small.le)
  rw [w.i.low] at hi
  exact hi.not_ge (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_pos (mul_pos w.pos h.basis.time) he).le) w.i.bot.le)
end Chambers.Jetty.Triangle