import ReefTurn261
import ReefReach261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Reef
open Offset (Raw)
variable {q B C d τ:ℝ}
open FourCycles.Confinement (Signed ZeroTrace HasRay LyapOrder)
variable {z:Space} {w:Site} {i:Kind}
namespace Tie
open Chambers.Affine
variable {a b r:ℝ}
open Lens (Little)
variable {f g:Coeff} {X:Matrix2} {v:Plane} {ε e s:ℝ}
theorem passage (h:Pushes X v (s • f) g) (hs:s<0) (hx:Affine.determinant X<0) (hf:f∈U):
    JoinedIn U (reflect f) (-g):=by
  have hp:Pushes X v ((-s) • f) (-g):=by
    apply Binest.push_vel h.nonsingular
    intro z
    rw [neg_smul,Node.neg_vel,Node.neg_vel,h.forward]
    ext <;> simp [act] <;> ring
  have hw:=Ascend.scale_push (mirror_push (reflect f)) (-s)
  rw [reflect_twice] at hw
  have hj:=joined_scale ((reflect_U _).mpr hf) (neg_pos.mpr hs)
  exact hj.trans ((hw.comp hp).joined (by
    rw [det_comp]
    exact mul_pos_of_neg_of_neg hx (by norm_num [mirror2,Affine.determinant,Affine.wedge])) hj.target_mem)
theorem little (h:Pushes X v (s • f) g) (hs:s≠0) {m n:Plane}
    (hb:∀ x∈Metric.ball m e,act X x+v∈Metric.ball n ε) (hf:Little f m e):Little g n ε:=by
  obtain ⟨K,hK,hf⟩:=hf
  let k:=clockChange f s hs
  have hk:(field (s • f)).PeriodicOrbit K:=by
    have he:=k.periodic hK
    change (field (s • f)).PeriodicOrbit (id '' K) at he
    simpa only [image_id] using he
  refine ⟨_,h.conjugacy.periodic hk,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact hb q (hf hq)
theorem radius {Y:Type*} [TopologicalSpace Y] {u:Y} {H:Y→Plane→Plane} {m n:Plane}
    (hc:ContinuousAt (fun z:Y×Plane=>H z.1 z.2) (u,m)) (hm:H u m=n) (he:0<ε):
    ∃δ>0,∀ᶠ w in 𝓝 u,∀ x∈Metric.ball m δ,H w x∈Metric.ball n ε:=by
  have ht:∀ᶠ z in 𝓝 (u,m),H z.1 z.2∈Metric.ball n ε:=
    hc.eventually_mem (by rw [hm];exact Metric.ball_mem_nhds n he)
  obtain ⟨P,hP,V,hV,h⟩:=mem_nhds_prod_iff.mp ht
  obtain ⟨δ,hδ,hb⟩:=Metric.mem_nhds_iff.mp hV
  exact ⟨δ,hδ,Eventually.mono hP fun w hw x hx=>h (a:=(w,x)) ⟨hw,hb hx⟩⟩
end Tie
end Chambers.Rock.Reef