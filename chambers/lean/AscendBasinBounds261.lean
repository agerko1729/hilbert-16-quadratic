import AscendBasinRegion261

/-! A compact parameter box at fixed angular pair. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {m : Plane} {E : ℝ}

def fill (p : Params) (z : Base) : Base :=
  (z.1,z.2.1,ceiling p z.1 z.2.1-(1+z.1)*z.2.2)
theorem fill_cont (p : Params) : Continuous (fill p) := by unfold fill ceiling;fun_prop

theorem from_area (h : Area p) : fill p (p.A,p.e,p.α)=base p := by
  unfold Params.α
  rw [height_eq h.range]
  have hv := (add_pos zero_lt_one h.pos).ne'
  simp only [fill,height,base,Prod.mk.injEq,true_and]
  field_simp
  ring

def hill (p : Params) (E : ℝ) : Set Base :=
  {v | v.1≤p.A ∧ E≤v.2.1 ∧ JoinedIn U (model p) (model (fit p v)) ∧
    Area (fit p v) ∧ ∃ b, (fit p v).field.trace b<0 ∧ Nonempty (Stack (fit p v) b)}

theorem compact_hill (p : Params) (E : ℝ) : IsCompact (closure (hill p E)) := by
  let K := |p.C+(1+p.q)*p.t^2| *(1+|p.A|)
  let M := Icc (2:ℝ) p.A ×ˢ (Icc E K ×ˢ Icc (0:ℝ) (K-E))
  have hM : IsCompact M := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc := hM.image (fill_cont p)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro v ⟨hv,he,_,ha,_⟩
  have hh := (fit p v).interpolate_e ha.pos ha.bank.ne'
  change v.2.1=(p.C+(1+p.q)*p.t^2)*(1-v.1)-(fit p v).β-(fit p v).α at hh
  have hl : 2<v.1 := ha.large
  have hk : (p.C+(1+p.q)*p.t^2)*(1-v.1) ≤ K := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
      constructor <;> linarith only [hl,hv,le_abs_self p.A])) (abs_nonneg _)
  have hb := ha.theta.trans ha.back
  refine ⟨(v.1,v.2.1,(fit p v).α),⟨⟨hl.le,hv⟩,⟨he,?_⟩,ha.alpha,?_⟩,from_area ha⟩
  · exact (by linarith only [hh,hk,hb,ha.alpha] : v.2.1≤K)
  exact (by linarith only [hh,hk,he,hb] : (fit p v).α≤K-E)

theorem Area.survives (hp : Index p) {v : ℕ → Base} {u : Base}
    (ht : Tendsto v atTop (𝓝 u)) (hh : ∀ n,Area (fit p (v n))) : Area (fit p u) := by
  have ha := ht.fst_nhds
  have hu : 2≤u.1 := ge_of_tendsto ha (Eventually.of_forall fun n => (hh n).large.le)
  obtain ⟨hm,hb,hf⟩ := margin_cont hp (by linarith : 0<u.1)
  have hm := hm.tendsto.comp ht
  have hb := hb.tendsto.comp ht
  have hf := hf.tendsto.comp ht
  refine ⟨hp.fit u,?_,ge_of_tendsto hm (Eventually.of_forall fun n => (hh n).alpha),?_,?_,?_,?_⟩
  · exact ge_of_tendsto ((ha.const_add 1).const_mul (1+2*p.q))
      (Eventually.of_forall fun n => (hh n).strength)
  · exact le_of_tendsto_of_tendsto (((ha.const_add 1).const_mul 2).mul_const p.θ) hb
      (Eventually.of_forall fun n => (hh n).beta)
  · exact le_of_tendsto (hb.mul hf) (Eventually.of_forall fun n => (hh n).cut)
  · exact fun h => le_of_tendsto ((hb.add hm).mul hf) (Eventually.of_forall fun n => (hh n).least h)
  exact fun h => le_of_tendsto_of_tendsto hm (ha.mul (hb.sub_const p.θ))
    (Eventually.of_forall fun n => (hh n).top h)

end Chambers.Ascend.Basin
