import DuplexPortSpan261

/-! All one-direction paired upper sinks with their
compulsory lower companion belong to a single component. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Ascend (score)
open Two (model)
open Chambers.Affine
variable {p q : Params}

theorem Wall.lands (h : Wall p) (s : ℝ) : endAt (detune p s)=p := by
  rw [terminal (detune_bay h.bay s)]
  exact h.focus.sheet_eq

theorem Alive.neutral (h : Alive p) (hn : score (endAt p)=0) :
    ∃q,Alive q ∧ JoinedIn U (model p) (model q) ∧ 0<score (endAt q) := by
  have hw := h.route.choose_spec.wall
  let v (x : ℝ) := detune (lower (endAt p) x) (p.R p.A)
  have h₀ : v 0=p := by
    dsimp only [v];rw [hw.lower_zero,endAt,Port.goes]
    change Two.rise p (p.j-1*p.R p.A+p.R p.A)=p
    rw [one_mul,sub_add_cancel];rfl
  have hc : Continuous (fun x => model (v x)) := by
    simp only [v,←tilt_model]
    exact tilt_reg.comp (continuous_const.prodMk (lower_cont _))
  have ht := hc.tendsto 0
  rw [h₀] at ht
  have hg : ∀ᶠ x in 𝓝 (0:ℝ),0≤x → Alive (v x) := by
    filter_upwards [ht.eventually h.ready] with x hx ha
    have hh := hw.lower ha
    exact hx _ (detune_bay hh.bay _) rfl (by rw [hh.height];exact h.route.choose_spec.front)
  obtain ⟨a,b,hu,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hg
  obtain ⟨x,hx,hy⟩ := exists_between hu.2
  have hp (s : ℝ) (hs : s∈Icc 0 x) := hh ⟨hu.1.trans_le hs.1,hs.2.trans_lt hy⟩ hs.1
  have hj := Two.Crest.line hc (a:=0) (b:=x) (by
    rw [uIcc_of_le hx.le];exact fun s hs => (hp s hs).valid)
  rw [h₀] at hj
  refine ⟨_,hp _ (right_mem_Icc.mpr hx.le),hj,?_⟩
  dsimp only [v];rw [(hw.lower hx.le).lands,hw.lower_score,hn,zero_add]
  exact mul_pos (sub_pos.mpr (hw.index hn.ge)) hx

theorem Alive.transfer (h : Alive p) :
    ∃q,Wall q ∧ Ready q ∧ 0≤score q ∧ arrive (model p) q := by
  have hw := h.route.choose_spec.wall
  rcases lt_trichotomy (score (endAt p)) 0 with hn|hn|hn
  · obtain ⟨a,ha,hb,hc,hj⟩ := hw.generic (h.negative (hw.lt.mpr hn)) hn
    exact ⟨_,ha,hb,hc,h.arrives.cross hj⟩
  · obtain ⟨a,ha,hj,ht⟩ := h.neutral hn
    have he := ha.route.choose_spec.wall
    exact ⟨_,he,he.first (he.gt.mpr ht),ht.le,ha.arrives.mono (fun _ h => hj.trans h)⟩
  exact ⟨_,hw,hw.first (hw.gt.mpr hn),hn.le,h.arrives⟩

theorem Alive.joins (h : Alive p) (h' : Alive q) : JoinedIn U (model p) (model q) := by
  obtain ⟨a,ha,hh,hn,hr⟩ := h.transfer
  obtain ⟨b,hb,hg,hm,hs⟩ := h'.transfer
  have ht := hr.cross (cover_surface ha hh hn hb hg hm)
  obtain ⟨_,ht,hs⟩ := (ht.and hs).exists
  exact ht.trans hs.symm

theorem joins {x y : Dual.Fields 1} (hx : Pop x.val) (hy : Pop y.val)
    (ha : sizes x.val 0=(3,2)) (hb : sizes y.val 0=(3,2)) : JoinedIn U x.val y.val := by
  obtain ⟨p,hp,hj⟩ := extract hx ha
  obtain ⟨q,hq,hk⟩ := extract hy hb
  exact (hj.trans (Affine.orient_joined (true,false) (hp.joins hq))).trans hk.symm

theorem secondary {x : Dual.Fields 1} (h : Pop x.val) (hn : sizes x.val 0=(3,1)) :
    ∃p,Alive p ∧ JoinedIn U x.val (reflect (-(model p))) := by
  obtain ⟨r,m,n,he,hf,hj,_,ht⟩ := h.once x.2.2.2.1.1 (by rw [x.2.2.2.1.2];exact zero_lt_one)
    x.2.2.2.2.1 (congrArg Prod.snd hn)
  have hm : sizes r.make n=(3,2) := by
    convert he.companion (a:=1) (b:=2) (by convert ht.trans hn using 1;norm_num) using 1;norm_num
  have hu := Parity.opp_joined hf
  obtain ⟨p,hp,hr⟩ := normalize he.opp hu.target_mem ((Parity.opp_sizes _ _).symm.trans hm)
  have h₁ := orient_joined (true,true) (hu.trans hr)
  change JoinedIn U (reflect (- -r.make)) (reflect (-model p)) at h₁
  rw [neg_neg] at h₁
  exact ⟨p,hp,hj.trans h₁⟩

theorem joins_secondary {x y : Dual.Fields 1} (hx : Pop x.val) (hy : Pop y.val)
    (ha : sizes x.val 0=(3,1)) (hb : sizes y.val 0=(3,1)) : JoinedIn U x.val y.val := by
  obtain ⟨p,hp,hj⟩ := secondary hx ha
  obtain ⟨q,hq,hk⟩ := secondary hy hb
  exact (hj.trans (Affine.orient_joined (true,true) (hp.joins hq))).trans hk.symm

theorem row {x y : Dual.Fields 1} (hx : Pop x.val) (hy : Pop y.val)
    (ha : sizes x.val 0=(3,2) ∨ sizes x.val 0=(3,1)) (he : sizes x.val 0=sizes y.val 0) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  apply Binest.same_component
  rcases ha with ha|ha
  · exact joins hx hy ha (he.symm.trans ha)
  exact joins_secondary hx hy ha (he.symm.trans ha)
end Chambers.Fence.Port