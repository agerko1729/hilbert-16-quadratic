import AscendDuetTouch261

/-! Closedness of the passive occupation away from genuine
    circuits. No converse from comparison graphs to circuits
    is needed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement One.Stable
open Bautin (model)
open Shelf (Site)
open WideLast (tail tail_le)
variable {f : Coeff} {v : Site} {x : U}

theorem real_circuit (N : Network f) : circuit f := by
  obtain ⟨z,hz⟩ := N.inhabit
  refine ⟨z,?_⟩
  have aux {a b : Space} (h : Relation.TransGen (graphOn f N.knots) a b) :
      Relation.TransGen (Chambers.edge f) a b := by
    induction h with
    | single h => exact .single h.2.2
    | tail h e ih => exact ih.tail e.2.2
  exact aux (N.go z hz z hz)

theorem Touch.present (h : Touch x v) (k : Flat (param v)) (hc : ¬circuit (model (param v))) :
    Carry (param v) := by
  let p := param v
  have hm : ¬circuit (model p.flipped) := by
    intro he
    have hg := (Bautin.Sky.exchange_push k.toLargerSide.hp).inverse.orbital.carry_circuit he
    have hp : -1/p.A≠0 := div_ne_zero (by norm_num) k.pos.ne'
    have ht := Bautin.circuit_scale (inv_ne_zero hp) hg
    rw [smul_smul,inv_mul_cancel₀ hp,one_smul] at ht
    exact hc ht
  obtain ⟨b,hb⟩ := h.banks k
  obtain ⟨m,hz,hy⟩ := find_zero k.toLargerSide.mirror
  have hw := hb.lower_well hz hy
  have hp := k.toLargerSide.pure_back k.pure
  obtain ⟨z,hz',hl⟩ := mem_closure_iff_seq_limit.mp h
  let Q := fun i=>(param (z i)).flipped
  have hf : Tendsto (fun i=>model (Q i)) (tail:Filter ℕ) (𝓝 (model p.flipped)) :=
    (mirror_cont k.toLargerSide).tendsto.comp (hl.mono_left tail_le)
  have hh : ∀i,∃ a r,Well (Q i) a ∧ Cross (Q i) a r := by
    intro i
    obtain ⟨⟨u,b,h,_,_⟩,a,⟨G,hG⟩,hy⟩ := (hz' i).1
    obtain ⟨r,hr⟩ := crossed hG.2.1 hy hG.1.1 hG.2.2
    exact ⟨a,r,h.lower_well hG.2.1 hy,hr⟩
  choose a r ha hr using hh
  have hA := track hw hf (Eventually.of_forall ha)
  let P i := launch (a i) (r i)
  have hG : ∀ᶠ i in (tail:Filter ℕ), ∃ G, (field (model (Q i))).PeriodicOrbit G ∧
      P i∈G ∧ Lift.up '' G⊆univ :=
    Eventually.of_forall fun i => ⟨_,(hr i).periodic,(hr i).launch_mem,subset_univ _⟩
  obtain ⟨x,hx,hg⟩ := Limit.periodic_within isClosed_univ hf (fun _ he=>(hp _ he).ne') hw.region.infinity
    (by rintro ⟨N,_⟩;exact hm (real_circuit N)) hG
  have hy' : x.2=m.2 := tendsto_nhds_unique (by simpa [P,launch] using hx.snd_nhds) hA.snd_nhds
  have he := hb.hot hz hy
  rcases hg with ⟨hk,htr⟩|⟨G,hG,hxG⟩
  · have heq := hw.unique x (hy'.symm ▸ hw.upper) ((evalu _ x).trans hk)
    exact (he.ne' ((trace _ _).trans (heq ▸ htr))).elim
  rw [model_field] at hG
  have hr : launch m (x.1-m.1)=x := by ext <;> simp [launch,hy']
  have hs := point hw hG (hr.symm ▸ hxG)
  exact ⟨m,⟨G,strong_orbit hG hz (horiz _) he.ne' hs⟩,hy⟩

end Chambers.Ascend.Duets
