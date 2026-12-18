import OvalRoots261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence
open Chambers.Affine
open Offset (Raw)
variable {f : Coeff} {p : Raw} {m : Plane}

theorem Pop.flip (h : Pop f) : Pop (reflect f) := by
  have hr := (reflect_U f).mpr h.regular
  have hp := SecWeak.profile_flip f
  have ha : angularTag (reflect f)=1 := (congrArg Prod.fst hp).trans h.dir
  have hn : (Zeros.saddles (reflect f)).ncard=0 := (congrArg (fun w => w.2.1) hp).trans h.none
  have hd : (Zeros.sources (reflect f)).ncard=(Zeros.sources f).ncard := congrArg (fun w => w.2.2.1) hp
  have he : (Zeros.sinks (reflect f)).ncard=(Zeros.sinks f).ncard := congrArg (fun w => w.2.2.2) hp
  have ht := (Zeros.profile_index h.regular).2
  have ht' := (Zeros.profile_index hr).2
  rw [h.degree,h.none] at ht
  rw [hd,he,hn] at ht'
  exact ⟨hr,ht'.symm.trans ht,ha,hn⟩

def reverseY (p : Raw) := {p with B:= -p.B,e:= -p.e,g:= -p.g}
theorem reversed_make (p : Raw) : (reverseY p).make=reflect p.make := by
  simp [reflect,Raw.make,reverseY]

theorem cw_low (hc : CW p.make m) : m.2<0 := by
  simpa [wedge,act,jac,Raw.make] using hc (1,0) (by simp)

theorem move_off (hr : p.make∈U) (he : vel p.make m=0) (ht : 0<tr p.make m) (hy : m.2<0) :
    ∃ (k : Raw) (n : Plane), k.g≠0 ∧ JoinedIn U p.make k.make ∧ n.2<0 ∧ vel k.make n=0 ∧
      0<tr k.make n ∧ sizes k.make n=sizes p.make m := by
  by_cases hg : p.g≠0
  · exact ⟨p,m,hg,JoinedIn.refl hr,hy,he,ht,rfl⟩
  have hg : p.g=0 := not_ne_iff.mp hg
  let q : ℝ → Raw := fun t => {p with g:=t}
  let g : ℝ → Coeff := fun t => (q t).make
  have hs : g 0=p.make := by simp [g,q,←hg]
  have hu : Continuous g := by unfold g q Raw.make;fun_prop
  have hv : Tendsto g (𝓝 0) (𝓝 p.make) := hs ▸ hu.tendsto 0
  obtain ⟨b,hb⟩ := Zeros.branch_exists he (simple_of_mem hr _ he)
  have hc : Tendsto b (𝓝 p.make) (𝓝 m) := by simpa [hb.start] using hb.continuous.tendsto
  have hh := tendsto_id.prodMk_nhds hc
  have ha := ((Zeros.tr_continuous.tendsto _).comp hh).eventually (Ioi_mem_nhds ht)
  have hl := ((continuous_snd.tendsto _).comp hc).eventually (Iio_mem_nhds hy)
  have hj := (Duet.Hyper.near_join hr).and (hl.and (hb.solves.and
    (ha.and (hh.eventually (Capture.mark_constant hr he)))))
  have hk := (hv.eventually hj).filter_mono (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨t,ht,hj,hl,he,ha,hc⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).and hk).exists
  exact ⟨q t,b (g t),ht.ne',hj,hl,he,ha,hc he⟩

end Chambers.Fence
