import SctCutSpace261
import SctCutScore261

/-! Uniform positivity of the averaged divergence
    need only hold on possible radial disks. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel
open Dulac (V)
variable {P : Base} {e δ : ℝ} {w : Plane}
def board := Metric.closedBall (0:Plane) 1 ×ˢ Metric.sphere (0:Plane) 1
def pleasant (P : Base) (e δ : ℝ) (w : Plane) := ∀ p∈board,feasible P p.1 →
  δ<V (v P e w) p.1 ∧ 0<Cut.avg e w δ (P,p)
theorem compact_board : IsCompact board := (isCompact_closedBall ..).prod (isCompact_sphere ..)
theorem pleasant.near (he : 1<e) (hd : 0<δ) (h : pleasant P e δ w) :
    ∀ᶠ Q in 𝓝 P,pleasant Q e δ w := by
  apply compact_board.eventually_forall_of_forall_eventually
  intro p hp
  have h₀ : Continuous (fun z : Base×(Plane×Plane)=>(z.1,z.2.1)) := by fun_prop
  by_cases hn : feasible P p.1
  · obtain ⟨hx,hy⟩:=h _ hp hn
    have hc : Continuous (fun z : Base×(Plane×Plane)=>V (v z.1 e w) z.2.1) :=
      contV.comp ((contv.comp continuous_fst).prodMk continuous_snd.fst)
    filter_upwards [hc.continuousAt.eventually_const_lt hx,
      (avg_cont he hd).continuousAt.eventually_const_lt hy] with x hx hy _
    exact ⟨hx,hy⟩
  filter_upwards [(closedFeasible.preimage h₀).isOpen_compl.eventually_mem hn] with x hx hf
  exact (hx hf).elim

theorem pleasant.clean (he : 1<e) (hd : 0<δ) (hd' : δ≤1) (h : pleasant P e δ w) :
    ∀ᶠ T in 𝓝 P,∀ Q : Base,Q.1=T.1 → Q.Loose → Hopf.Clean Q.W 0 := by
  filter_upwards [h.near he hd] with T ha Q heq hq
  obtain ⟨u,z⟩:=T;obtain ⟨t,x⟩:=Q;change t=u at heq;subst t
  let Q : Base:=(u,x)
  change Q.Loose at hq
  change pleasant Q e δ w at ha
  apply hq.clean
  intro K hk
  let F:=force Q e w
  have hv' {p} (hp : p∈rim K) (u) (hu : u∈Metric.sphere (0:Plane) 1) :=
    ha (p,u) ⟨(by simpa using bounded hq hk hp),hu⟩ (allowed hq.gap hk (Guard.rim_closure hp))
  have ht {p} (hp : p∈rim K) : ∀ s∈Icc (0:ℝ) 1,δ≤V (v Q e w) (s • p) := by
    intro s hs
    exact value_ge hd' (hv' hp (1,0) (by simp)).1.le hs
  have hf {p} (hp : p∈rim K) : Flux.smooth F 0 p := by
    intro s hs;rw [Flux.ray,zero_add];exact smooth he (hd.trans_le (ht hp s hs)).ne'
  have hh : (zeros Q.W).Finite := by
    apply ((finite_singleton ((1,0):Plane)).insert 0).subset
    intro p hp;exact (eq_or_ne p 0).imp_right (fun hn=>hq.gap.solve hn hp)
  apply hk.no_rise hh (Flux.flux F 0) (fun _ hp=>(hf hp).cont)
  intro z t k hk' hp hv hz
  have hp' := hk.nonzero hp.1
  have hpar : Affine.wedge (k • vel Q.W (z t)) (F (z t))=0 := by simp [F,force,Affine.wedge];ring
  have hh:=Flux.rate (m:=0) hz (by rw [sub_zero]; exact hf hp) hpar
  simp only [sub_zero] at hh
  change 0<deriv (fun s=>Flux.flux F 0 (z s)) t
  rw [hh.deriv]
  apply mul_pos
  · change 0<Affine.wedge (z t) (k • vel Q.W (z t))
    rw [Wheel.wedge_scale₂];exact mul_pos hk' hv
  obtain ⟨p,hp₁,hp₂⟩:=repr hp'
  change 0<Flux.mean (force Q e w) 0 (z t)
  rw [avg_eq he hd hp₂ (ht hp)]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp')) (hv' hp p hp₁).2

end Chambers.Sct.Cut