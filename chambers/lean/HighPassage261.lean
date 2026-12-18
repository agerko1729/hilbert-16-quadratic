import HighPack261

/-! Openness in the six scalar parameters, including at zero
complex height. The strict tests do not invoke any dynamics at
the degenerate field. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Chart.Pair.Data

structure Vary (b : ℝ → Data) (t : ℝ) : Prop where
  k : ContinuousAt (fun s => (b s).k) t
  A : ContinuousAt (fun s => (b s).A) t
  B : ContinuousAt (fun s => (b s).B) t
  W : ContinuousAt (fun s => (b s).W) t
  h : ContinuousAt (fun s => (b s).h) t
  d : ContinuousAt (fun s => (b s).d) t

def Passage (a : Data) := a.Narrow ∨ ∃ s, a.Corridor s
theorem pass (a : Data) (h : a.Good) (hp : a.Passage) (hf : Free a.F) :
    ∃ f, Nonfocal f ∧ JoinedIn U a.F f := by
  rcases hp with hp|⟨s,hp⟩
  · exact a.path_end h hp hf
  exact a.corridor_end h hp hf

namespace Vary
variable {b : ℝ → Data} {t : ℝ} (hb : Vary b t)
include hb

theorem narrow (hg : (b t).Narrow) : ∀ᶠ x in 𝓝 t, (b x).Narrow := by
  obtain ⟨hk,hA,hB,hW,hh,hd⟩ := hb
  have hc : ContinuousAt (fun s => (b s).sigma) t := hW.neg.sub hA
  have he : ContinuousAt (fun s => (b s).bend) t := by unfold bend;fun_prop
  have hu : ContinuousAt (fun s => 4*(b s).k*((b s).A+(b s).B)*(b s).A*(b s).S (-(b s).A)) t := by
    unfold S;fun_prop
  have hv : ContinuousAt (fun s => ((b s).target (b s).k)^2) t := by unfold target;fun_prop
  filter_upwards [continuousAt_const.eventually_lt hc hg.width,(hA.mul hc).eventually_lt he hg.bend,
    hu.eventually_lt hv hg.left] with x a h h'
  exact ⟨a,h,h'⟩

theorem corridor {s : ℝ} (hg : (b t).Corridor s) : ∀ᶠ x in 𝓝 t, (b x).Corridor s := by
  obtain ⟨hk,hA,hB,hW,hh,hd⟩ := hb
  have hc : ContinuousAt (fun x => (b x).travel s) t := (hW.add hA).add_const _
  have he : Vary (fun x => (b x).stop s) t := ⟨hk,hA,hB,hW.sub hc,hh,hd⟩
  have hu : ContinuousAt (fun x => (b x).l*(b x).h) t := by unfold l;fun_prop
  have hv : ContinuousAt (fun x => 4*(b x).k*((b x).A+(b x).B)*(b x).A*(s^2+(b x).h)) t := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt hA hg.bound,hA.eventually_lt hB hg.order,
    hW.eventually_lt hB hg.before,continuousAt_const.eventually_lt hc hg.time,
    hu.eventually_lt continuousAt_const hg.head,hv.eventually_lt (hd.pow 2) hg.tail,he.narrow hg.finish]
    with x a₁ a₂ a₃ a₄ a₅ a₆ a₇
  exact ⟨hg.gap,a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩

theorem passage (hg : (b t).Passage) : ∀ᶠ x in 𝓝 t, (b x).Passage := by
  rcases hg with h|⟨s,h⟩
  · exact (hb.narrow h).mono fun _ h => .inl h
  exact (hb.corridor h).mono fun _ h => .inr ⟨_,h⟩

end Vary
theorem pack_cont {f : ℝ → Coeff} {A B : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousAt f t) (ha : ContinuousAt A t) (hb : ContinuousAt B t)
    (hk : 1 < f t 3) (hu : 0 < A t) (hv : 0 < B t) :
    Vary (fun x => pack (f x) (A x) (B x)) t := by
  have hc (i : Fin 12) : ContinuousAt (fun s => f s i) t := (continuous_apply i).continuousAt.comp hf
  have h₀ := zero_lt_one.trans hk
  have hm : ContinuousAt (fun x => mid (f x) (A x) (B x)) t := by
    unfold mid;fun_prop (disch := positivity)
  refine ⟨hc 3,ha,hb,hm,?_,?_⟩ <;> unfold pack <;> dsimp only <;> fun_prop (disch := positivity)

end Chambers.Chart.Pair.Data
