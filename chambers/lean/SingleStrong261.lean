import DuplexStrong261

/-! Secant normalization of an occupied source with an empty sink. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Adapt
open Chambers.Affine Wheel
open Zeros (sources)
open Node.Elliptic (Usable)
variable {f : Coeff} {p q : Plane} {a : Pair} {e : ℝ}

def twistY (a : Pair) (d : ℝ) : Pair := {a with μ:=d}

theorem perturb (ha : a.Good) (hu : a.form e∈U) (hg : Usable (a.form e)) (ht : |e|<a.β)
    (hl : leadingTag (a.form e)=0) (hn : sizes (a.form e) (1,0)=(1,1)) :
    ∃b:Pair,b.Rider e 1 ∧ Usable (b.form e) ∧ |e|<b.β ∧ JoinedIn U (a.form e) (b.form e) := by
  have hc : Continuous (fun d => (twistY a d).form e) := by
    apply continuous_pi;intro i;fin_cases i <;>simp [Pair.form,twistY] <;>fun_prop
  have he : Tendsto (fun d => (twistY a d).form e) (𝓝 a.μ) (𝓝 (a.form e)) := hc.tendsto _
  have hi : (1:ℝ)^2=1 := by norm_num
  have hne : ∃ᶠ x in 𝓝 a.μ,x≠0 := by
    by_cases hm : a.μ=0
    · rw [hm]
      exact ((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono
        (fun _ h => h.ne')).frequently.filter_mono nhdsWithin_le_nhds
    exact (eventually_ne_nhds hm).frequently
  have hf := (he.prodMk_nhds tendsto_const_nhds).eventually (Capture.mark_constant hu (a.root hi))
  obtain ⟨d,hd,hj,hv,hw⟩ := (hne.and_eventually
    ((he.eventually (Duet.Hyper.near_join hu)).and ((he.eventually hg.near).and hf))).exists
  let b := twistY a d
  have hg' : b.Good := ha
  have hl' := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hl
  have hz := hj.target_mem
  have hp : b.RailData := ⟨hg',hd,b.good_degree hg' (regular_of_mem hz) hl',(b.delta_eq e 0).trans_ne (delta_ne_zero hz)⟩
  have hmark : sizes (b.form e) (1,0)=(1,1) := (hw (b.root hi)).trans hn
  have h₀ : occupied (b.form e) (1,0) := by rw [occupied_iff,hmark];norm_num
  have hpos : 0<tr (b.form e) (1,0) := by rw [b.rate];change 0<e+a.β*1;linarith only [(abs_lt.mp ht).1]
  have hr : b.Rider e 1 := ⟨hp,hi,hz,hpos,h₀,by rw [hmark],fun hu => by
    have hh := unique_of_equal (p:=(1,0)) (by rw [hmark];rfl) hu;norm_num at hh⟩
  exact ⟨b,hr,hv,ht,hj⟩

theorem mixed_strong (hu : f∈U) (hp : p∈sources f) (hq : q∈Zeros.sinks f)
    (hn : p≠q) (hs : 0<Network.sense f p) (hh : sizes f p=(1,1)) (hl : leadingTag f=0)
    (hg : Usable f) :
    ∃ (a : Pair) (e : ℝ),a.Rider e 1 ∧ Usable (a.form e) ∧ |e|<a.β ∧ JoinedIn U f (a.form e) := by
  have ho : occupied f p := by rw [occupied_iff,hh];norm_num
  have ha : Tests.At f p := ⟨hp.1,hp.2.1,Binest.occ_present ho⟩
  obtain ⟨a,e,h₁,hM⟩ := normalize ha hs ⟨hq.1,hq.2.1⟩ hn
  have hpos := positive ha hs hq.1 hn
  have hj := (hM.joined hpos (hM.regular.mp hu)).symm
  have hu' := hj.target_mem
  have hL := (tags_eq (mk_eq_of_joined hj.joined_subtype)).2.symm.trans hl
  have hcross := a.good_degree h₁ (regular_of_mem hu') hL
  have hmark := hM.sizes_eq Duet.R
  rw [p_point,hh] at hmark
  change sizes (a.form e) (1,0)=(1,1) at hmark
  have h₀ : occupied (a.form e) (1,0) := by rw [occupied_iff,hmark];norm_num
  have he : |e|<a.β := by
    have hb₁ := (hM.eigenvalues Duet.R).1
    have hb₂ := (hM.eigenvalues Duet.L).1
    rw [p_point,Duet.R,a.rate] at hb₁
    rw [q_point,Duet.L,a.rate] at hb₂
    rw [abs_lt]; constructor <;> linarith only [hb₁,hb₂,hp.2.2,hq.2.2]
  obtain ⟨b,hb,hg,h₃,hJ⟩ := perturb h₁ hu' (hg.pull hM hpos) he hL hmark
  exact ⟨b,e,hb,hg,h₃,hj.trans hJ⟩

theorem mixed_generic (hu : f∈U) (hp : Rotor f) (ht : 0<tr f 0) (hr : profile f=(1,2,1,1))
    (hh : sizes f 0=(1,1)) :
    ∃ (a : Pair) (e : ℝ),a.Rider e 1 ∧ Usable (a.form e) ∧ |e|<a.β ∧ JoinedIn U f (a.form e) := by
  have hsource : (sources f).ncard=1 := congrArg (fun z => z.2.2.1) hr
  have hsi : (Zeros.sinks f).ncard=1 := congrArg (fun z => z.2.2.2) hr
  have hsa : (Zeros.saddles f).ncard=2 := congrArg (fun z => z.2.1) hr
  have hl : leadingTag f=0 := by rw [←(Zeros.profile_index hu).2,hsource,hsi,hsa];norm_num
  have hi : ¬badInfinity f := fun h => no_event hu (.inr (.inl h))
  have ho := Node.Elliptic.tilt_dense hi hl (congrArg Prod.fst hr)
  have htilt : Tendsto (tilt f) (𝓝 0) (𝓝 f) := by simpa only [tilt_base] using (tilt_cont f).tendsto 0
  obtain ⟨v,hg,hj,hg'⟩ := (ho.and_eventually ((htilt.eventually (Duet.Hyper.near_join hu)).and
    ((htilt.prodMk_nhds tendsto_const_nhds).eventually (Capture.mark_constant hu hp.base)))).exists
  let g := tilt f v
  have hz := hp.tilted v
  have hG : sizes g 0=(1,1) := (hg' hz.base).trans hh
  have h₀ : occupied g 0 := by rw [occupied_iff,hG];norm_num
  have hb : (0:Plane) ∈ sources g := ⟨hz.base,Binest.det_pos h₀,(tilt_trace _ _).symm ▸ ht⟩
  have hs : 0<Network.sense g 0 := by simpa [Network.sense,initial,act,wedge] using hz.rot (1,0) (by simp)
  have hcomp := mk_eq_of_joined hj.joined_subtype
  have hn : (Zeros.sinks g).ncard=1 := (congrArg (fun z => z.2.2.2) (profile_eq hcomp).symm).trans hsi
  obtain ⟨q,hq⟩ := ncard_eq_one.mp hn
  have hq : q∈Zeros.sinks g := by simp [hq]
  have hq' : (0:Plane)≠q := fun he => hb.2.2.not_ge (he.symm ▸ hq.2.2.le)
  obtain ⟨a,e,ha,hu,he,hv⟩ := mixed_strong hj.target_mem hb hq hq' hs hG ((tags_eq hcomp).2.symm.trans hl) hg
  exact ⟨a,e,ha,hu,he,hj.trans hv⟩
end Chambers.Twin.Adapt