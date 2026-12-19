import LagoonTrim261
import LagoonHighland261
import LagoonSunset261

/-! Coverage of both same-side orders by four families. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
theorem Sec.Reef.finish {e:Sec} {i:ℝ} (h:e.Reef i f) (ho:(field f).cycles.encard=1):Sheet.HighHeat f ∨ Sheet.LowHeat f:=by
  let Y:=Bar.read e.r e.α i i
  obtain ⟨hc,hm,he,hd,_,hk⟩:=Bar.wall_read h
  obtain ⟨a,j,hs,hY⟩:=Bar.here hc hm.le he hd
  have hu:Y.base=Bar.tag a j (Bar.drift a j Y.m):=(congrArg Bar.base hY).trans hs.form
  have ht:0<Bar.drift a j Y.m:=hd.trans_eq (congrArg Base.d hu)
  rcases hs.slide ht ho (hY ▸ hk) with hf|hf|⟨ha,hf⟩
  · exact .inl hf
  · exact .inr hf
  exact Bar.Break.trim ha hs.j ho hf
end Lagoon
namespace Sheet
variable {a:Sheet}
theorem bears.inward (hf:a.bears f) (h:a.Valid) (hi:a.Inner) (hh:a.ashore)
    (ho:(field f).cycles.encard=1):HighHeat f ∨ LowHeat f:=by
  rcases le_or_gt 0 (a.σ 0) with hs|hs
  · exact hf.high h hi hh ho hs
  rcases le_or_gt 0 a.sign with he|he
  · exact hf.hot hi h he
  have hg:a.Site a.u a.v:=⟨h,hi,.inr ⟨rfl,rfl,hs⟩⟩
  have hv:=hg.air (hg.expands hf ho) he
  let e:=a.arm a.u
  let X:Lagoon.Tank:=(a,(e.α,e.d))
  have ht:X.Wind e f:=⟨⟨⟨e.self,rfl,rfl⟩,hg,hv.time.le⟩,le_rfl,le_rfl,he,hh,hf⟩
  rcases ht.out ho hi.2.1 hv.time with hj|hj|⟨_,_,hj⟩
  · exact .inl hj
  · exact .inr hj
  exact hj.finish ho
theorem Valid.same_sink (h:a.Valid) (hu:0<a.u) (ht:t≤0) (hp:t^2<4*a.Δ)
    (hj:JoinedIn U f (reverse (a.F t))) (ho:(field f).cycles.encard=1):
    OuterHeat f ∨ HighHeat f ∨ LowHeat f:=by
  rcases h.order with hs|hv|hi
  · exact (hs.1.not_gt (hu.trans h.sorted.1)).elim
  · exact .inl (h.outer_heat hv ht hp hj ho)
  obtain ⟨hf,hm⟩:=h.sink hu ht hp hj ho
  exact .inr (hf.inward h hi hm.localClass ho)
end Sheet
end Chambers.Sct.Inlet
