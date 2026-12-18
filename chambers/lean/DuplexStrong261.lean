import DuplexAdapt261
import DuplexUsable261
import DuplexMeet261
import HyperNear261

/-! Every same-source one-cycle field with a single angular
direction admits a secant representative in which the multiplier
test applies on the entire decreasing trace segment. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Twin.Adapt
open Chambers.Affine Wheel
open Zeros (sources)
open Node.Elliptic (Usable)
variable {f : Coeff} {p q : Plane} {a : Pair} {e : ℝ}

theorem strong (hu : f∈U) (hp : p∈sources f) (hq : q∈sources f)
    (hn : p≠q) (hs : 0<Network.sense f p) (hh : sizes f p=(1,1)) (hl : leadingTag f=0)
    (hg : Usable f) :
    ∃ (a : Pair) (e : ℝ),a.Rider e 1 ∧ Usable (a.form e) ∧ |a.β|<e ∧ JoinedIn U f (a.form e) := by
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
  have he : |a.β|<e := by
    have hb₁ := (hM.eigenvalues Duet.R).1
    have hb₂ := (hM.eigenvalues Duet.L).1
    rw [p_point,Duet.R,a.rate] at hb₁
    rw [q_point,Duet.L,a.rate] at hb₂
    rw [abs_lt]; constructor <;> linarith only [hb₁,hb₂,hp.2.2,hq.2.2]
  obtain ⟨G,hG,hv,hS⟩ := h₀
  have hi : (1:ℝ)^2=1 := by norm_num
  have hv' := Pair.nonzero_skew h₁ hcross he ⟨hG.1,hS,a.root hi⟩ (a.regular_axis h₁ hi)
  have hr : a.Rider e 1 := ⟨⟨h₁,hv',hcross,(a.delta_eq e 0).trans_ne (delta_ne_zero hu')⟩,hi,hu',a.source he hi,
    ⟨G,hG,hv,hS⟩,by rw [hmark],fun hu => by
      have hh := unique_of_equal (p:=(1,0)) (by rw [hmark];rfl) hu;norm_num at hh⟩
  exact ⟨a,e,hr,hg.pull hM hpos,he,hj⟩

theorem generic (hu : f∈U) (hp : Rotor f) (ht : 0<tr f 0) (hr : profile f=(1,2,2,0))
    (hh : sizes f 0=(1,1)) :
    ∃ (a : Pair) (e : ℝ),a.Rider e 1 ∧ Usable (a.form e) ∧ |a.β|<e ∧ JoinedIn U f (a.form e) := by
  have hsource : (sources f).ncard=2 := congrArg (fun z => z.2.2.1) hr
  have hsi : (Zeros.sinks f).ncard=0 := congrArg (fun z => z.2.2.2) hr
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
  have hn : (sources g).ncard=2 := (congrArg (fun z => z.2.2.1) (profile_eq hcomp).symm).trans hsource
  obtain ⟨q,hq,hq'⟩ : ∃ q∈sources g,(0:Plane)≠q := by
    obtain ⟨r,s,hrs,he⟩ := ncard_eq_two.mp hn
    by_cases hx : (0:Plane)=r
    · exact ⟨s,by simp [he],hx.trans_ne hrs⟩
    exact ⟨r,by simp [he],hx⟩
  obtain ⟨a,e,ha,hu,he,hv⟩ := strong hj.target_mem hb hq hq' hs hG ((tags_eq hcomp).2.symm.trans hl) hg
  exact ⟨a,e,ha,hu,he,hj.trans hv⟩
end Chambers.Twin.Adapt