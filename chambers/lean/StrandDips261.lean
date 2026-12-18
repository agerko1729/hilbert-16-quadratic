import StrandRate261

/-! A descending saddle tail remains
    descending under all sufficiently
    small changes of the marked field. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Strand
open Chambers.Affine

namespace Thread
variable {u:Site} (T:Thread u) (x:ℝ)
theorem drops : ∀ᶠ w:Trace in 𝓝 u ×ˢ atBot,
    vel w.1.1 w.1.2=0 → ((vel w.1.1 (T.play x w)).2<0 ↔ x<0):=by
  have hy:0<(tangent T.W (u,0)).2:=by rw [T.base];exact one_pos
  have hu:0<spur u:=T.good.above
  have hr:=drift x T.good
  have hf:Tendsto (Prod.fst:Trace→Site) (𝓝 u ×ˢ atBot) (𝓝 u):=tendsto_fst
  filter_upwards [hr.eventually T.ode,
    hr.eventually ((tangent_at T.analytic).continuousAt.snd.eventually_const_lt hy),
    hf.eventually (T.good.at_spur.continuousAt.eventually_const_lt hu)] with w ho hy hu hv
  have he: (spur w.1*x*Real.exp (spur w.1*w.2))*(tangent T.W (run x w)).2=
      (vel w.1.1 (T.play x w)).2:=by
    rw [mul_assoc (spur w.1)]
    exact congrArg Prod.snd (ho hv)
  rw [←he]
  constructor
  · intro hz
    by_contra! hn
    exact hz.not_ge (by positivity)
  intro hx
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hu hx) (Real.exp_pos _)) hy

theorem descending {z:ℝ→Plane} (he:vel u.1 u.2=0) (hz:∀ᶠ t in atBot,z t=T.play x (u,t))
    (hd:∀ᶠ t in atBot,(vel u.1 (z t)).2<0):
    ∀ᶠ w:Trace in 𝓝 u ×ˢ atBot,vel w.1.1 w.1.2=0 → (vel w.1.1 (T.play x w)).2<0:=by
  have ht:Tendsto (fun t:ℝ=>(u,t)) atBot (𝓝 u ×ˢ atBot):=tendsto_const_nhds.prodMk tendsto_id
  obtain ⟨t,hz,hd,hp⟩:=(hz.and (hd.and (ht.eventually (T.drops x)))).exists
  rw [hz] at hd
  exact (T.drops x).mono fun _ h he'=>(h he').mpr ((hp he).mp hd)
end Thread
end Chambers.Strand
