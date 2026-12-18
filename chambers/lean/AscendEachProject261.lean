import AscendEachMass261

/-! Compactness of noncontracting flight data rules out both
    hidden affine zeros and a first-side saddle connection. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles
open ChamberFlightGap (lesser greater Clear)
open ChamberFlightConvergence (Returns)
open ChamberFlightRadius (euclid)
open Bautin.Sky (Flight)
variable {p : Params} {b : Positive.Profile} {m : Plane}

variable {x : U}

theorem Alert.box (h : Alert x p) : ∃b,FullBox p b := by
  have hw := h.close.side
  obtain ⟨b,hb⟩ := h.close.plank
  let w := fit p (start p,0,0)
  have hc : base p∈lift w '' fullBody w (edge p) := by
    apply closure_minimal _ ((compact_fullBody w _).image (lift_cont w)).isClosed h
    rintro u ⟨hu,hh⟩
    obtain ⟨m,r,hr⟩ := hu.alarm hh
    obtain ⟨a,ha⟩ := hr.box
    obtain ⟨z,hz,he⟩ := envelope (x:=x) (p:=p) hu
    change lift p z=u at he
    have hv : w.A≤u.1 := by rw [←he];exact hz.1.1.1
    exact FullBox.inside (p:=w) ha hv (hr.band.edge_le ha)
  obtain ⟨s,⟨h₁,h₂,h₃,h₄,_,_,h₅⟩,he⟩ := hc
  have ha : 0<s.1 := (div_pos (left_k hw) (by norm_num : (0:ℝ)<1000)).trans_le h₁
  have hr := ha.trans_le h₃
  have hidx : 0<One.index w := div_pos (left_k (p:=p) hw) hw.left
  have hs : 0<s.2.2 := by nlinarith only [hidx,h₄]
  let a : Positive.Profile := { b with A:=s.1,ρ:=s.2.1,S:=s.2.2,A_pos:=ha,ρ_pos:=hr,S_pos:=hs }
  have h' : Positive.Represents (fit p (lift p s)) a := by
    refine ⟨hb.q,rfl,?_⟩
    intro y
    rw [factors hw.hp s ha y,←hb.toRepresents.u_eq]
    rfl
  have he' : FullBox (fit p (lift p s)) a := by
    refine ⟨h',h₃,h₄,?_⟩
    split at h₅
    · rename_i hi
      exact .inl ⟨h',hi,h₅.1,h₃,h₄,h₅.2⟩
    · rename_i hi
      exact .inr ⟨le_of_not_gt hi,h₅⟩
  change lift p s=base p at he
  rw [he] at he'
  exact ⟨_,he'⟩

theorem projection_alarm (h : FullBox p b) (hb : Band p)
    {v : ℕ → Base} {m' : ℕ → Plane} (hv : Tendsto v atTop (𝓝 (base p)))
    (hm : Tendsto m' atTop (𝓝 m))
    {c : ℕ → ℝ} (u : ∀ n, Alarm (fit p (v n)) (m' n) (c n)) :
    p.field.eval m=0 ∧ p.A≤m.2 ∧ ¬Nonempty (Flight p) ∧ Short p := by
  let w := hb.toLargerSide
  let q (n : ℕ) := fit p (v n)
  choose B hB using fun n => (u n).box
  have hc : ChamberPeriodicLimit.converges (fun n => (q n).field) p.field := by
    simpa only [ChamberPeriodicLimit.converges,Function.comp_def,original,q] using
      (fit_reg p).continuous.continuousAt.tendsto.comp hv
  have ev : Continuous (fun z : Base × Plane => (fit p z.1).field.eval z.2) := by
    simp only [fit,Params.field,Field.eval,Poly.eval];fun_prop
  have hzero : p.field.eval m=0 := by
    apply tendsto_nhds_unique (ev.continuousAt.tendsto.comp (hv.prodMk_nhds hm))
    exact tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (u n).cross.zero.symm))
  have ha : p.A≤m.2 := le_of_tendsto_of_tendsto hv.fst_nhds hm.snd_nhds
    (Eventually.of_forall (fun n => (u n).above.le))
  refine ⟨hzero,ha,?_⟩
  have soft : Soft p := by
    intro y hy
    have hc : Continuous (fun t : Base => (fit p t).R y) := by
      simp only [Params.R,Params.xNull,fit];fun_prop
    apply ge_of_tendsto (hc.continuousAt.tendsto.comp hv)
    filter_upwards [hv.fst_nhds.eventually (Ioi_mem_nhds hy.2)] with n hn
    exact ((u n).short (hB n) y ⟨hy.1,hn⟩).le
  have hd := (h.cap_zero w soft hzero ha).2
  have hz : ChamberFlightGap.Clear true p m := fun _ _ hx ht => h.unique_zero w soft hzero ha ht hx
  choose G P r hG hs hr ht using fun n => middle (u n).cross (u n).rise
  have H : Returns q m' G true P r :=
    ⟨fun n => (u n).cross.zero,hs,hG,hr,Eventually.of_forall ht⟩
  rcases ChamberFlightConvergence.sequence H hc hm ⟨w.pos,w.left,w.right⟩ hd (gap_larger w) hz with hf|hf
  swap
  · obtain ⟨_,_,_,_,L,_,J,_⟩ := hf
    obtain ⟨Q,x,hQ⟩ := J.returns
    obtain ⟨x,hx⟩ := crossed hzero (w.pos.trans_le ha) hQ.periodic J.enclosed
    refine ⟨hb.excludes hx,?_⟩
    exact fun _ hy => h.projection J.upper hQ (J.physical hQ).2 hzero ha J.enclosed hy
  refine ⟨hb.sink hzero (w.pos.trans_le ha) hf.1.le,?_⟩
  intro y hy
  rcases lt_or_ge (N p y) 0 with hl|hl
  swap
  · exact h.short (by linarith [hy.1]) hy.2 hy.1.ne' hl
  have hg : Continuous (fun t : Base => N (fit p t) y) := by simp only [N,fit];fun_prop
  have hneg : ∀ᶠ n in atTop, N (q n) y<0 :=
    (hg.continuousAt.tendsto.comp hv).eventually (Iio_mem_nhds hl)
  have hp : 0<m.2-y := sub_pos.mpr (hy.2.trans_le ha)
  obtain ⟨n,hn,hyn,hh⟩ := (hneg.and ((hv.fst_nhds.eventually (Ioi_mem_nhds hy.2)).and
    (hf.2 (m.2-y) hp))).exists
  obtain ⟨z,hz,hzy⟩ := (hB n).reaches (hG n) (hr n) (ht n) ⟨hy.1,hyn⟩ hn
  have hdist := hh z hz
  have hsq := ChamberFlightRadius.euclid_sq (z-m)
  simp only [Prod.snd_sub] at hsq
  have lower : m.2-z.2 ≤ euclid (z-m) := by
    nlinarith only [hsq,sq_nonneg (z-m).1,ChamberFlightRadius.euclid_nonneg (z-m)]
  linarith only [lower,hzy,hdist]

theorem Alert.project (h : Alert x p) : ¬Nonempty (Flight p) ∧ Short p := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp h
  choose a c u using fun n => (hv n).1.alarm (hv n).2
  obtain ⟨m,φ,hφ,hm⟩ := mark_subseq ht h.close.side.infinity (fun n => (u n).cross.zero)
  exact (projection_alarm (c:=c ∘ φ) h.box.choose_spec h.close.band (ht.comp hφ.tendsto_atTop) hm
    (fun n=>u (φ n))).2.2

theorem Alert.pure (h : Alert x p) : Bautin.Sky.Pure (Bautin.model p) :=
  h.box.choose_spec.pure h.close.side h.project.2

theorem Alert.tall (h : Alert x p) : 2/3<p.q ∧ p.A<2 := OneEach.tall h.close.band h.box.choose_spec

theorem Alert.room (h : Alert x p) : 1<Shelf.room p p.A := by
  have he := mul_lt_mul_of_pos_left h.tall.2 (left_k h.close.side)
  unfold Shelf.room Params.k at *
  linarith only [h.tall.1,he]

end Chambers.Ascend.Duets.OneEach
