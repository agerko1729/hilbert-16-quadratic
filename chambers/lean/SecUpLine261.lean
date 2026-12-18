import SecDown261

/-! A transverse line misses a closed radial disk if
the field is nowhere tangent on the intersection. In
particular convexity of the disk need not be assumed. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Up
open Chambers.Affine Wheel
variable {f : Coeff} {K H : Set Plane} {v : Plane} {b : ℝ}

def ht (b : ℝ) (p : Plane) := 1-p.1+b*p.2
def line (b y : ℝ) : Plane := (1+b*y,y)
def clear (f : Coeff) (K : Set Plane) (b : ℝ) :=
  ∀ p∈closure (inner K),ht b p=0 → wedge (vel f p) (b,1)≠0

theorem no_crossing (h : Guard f K) (hn : ∀ p∈closure (inner K),ht b p=0 → wedge (vel f p) v≠0)
    (hv : v.1=b*v.2) (hy : v.2≠0) :
    ∀ p∈closure (inner K),ht b p=0 → ¬0<wedge (vel f p) v := by
  intro p hp hs hm
  let S:=closure (inner K) ∩ {q | ht b q=0 ∧ 0≤wedge (vel f q) v}
  have hc : Continuous (fun p => wedge (vel f p) v) := by unfold wedge vel hom;fun_prop
  have hk : IsCompact S := h.compact_inner.inter_right
    ((isClosed_eq (by unfold ht;fun_prop) continuous_const).inter (isClosed_le continuous_const hc))
  let W:=fun p : Plane => v.2*p.2
  have hW : Continuous W := by unfold W;fun_prop
  obtain ⟨q,⟨hq,hs,hh⟩,hb⟩ := hk.exists_isMaxOn ⟨p,hp,hs,hm.le⟩ hW.continuousOn
  have hw : 0<wedge (vel f q) v := hh.lt_of_ne (hn _ hq hs).symm
  let g:=fun u : ℝ => q+u • v
  have he : g 0=q := by simp [g]
  have hd : HasDerivAt g v 0 := by
    simpa [g] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add q)
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 q) := by
    simpa only [he] using hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have h₁ : ∀ᶠ u in 𝓝[>] (0:ℝ),g u∈inner K := by
    rcases h.closure_cases hq with hq|hq
    · exact hlim.eventually ((inner_open h.finiteSize.isClosed).eventually_mem hq)
    exact h.curve_future hd (he.symm ▸ hq) (he.symm ▸ hw)
  obtain ⟨u,hu,h₁,h₂⟩ := (eventually_mem_nhdsWithin.and
    (h₁.and (hlim.eventually (hc.continuousAt.eventually_const_lt hw)))).exists
  have h₃ : ht b (g u)=0 := by simp [g,ht,hv];unfold ht at hs;linarith only [hs]
  have hle := hb (show g u∈S from ⟨subset_closure h₁,h₃,h₂.le⟩)
  change W (g u)≤W q at hle
  simp [g,W] at hle
  linarith only [hle,mul_pos (show 0<u from hu) (sq_pos_of_ne_zero hy)]

theorem clear.avoids (h : clear f K b) (hk : Guard f K) (p : Plane) (hp : p∈closure (inner K)) :
    ht b p≠0 := by
  intro hs
  rcases lt_or_gt_of_ne (h _ hp hs) with he|he
  · have hw (q : Plane) : wedge (vel f q) (-b,-1)= -wedge (vel f q) (b,1) := by unfold wedge;ring
    have hv : ∀ p∈closure (inner K),ht b p=0 → wedge (vel f p) (-b,-1)≠0 := by
      intro q hq hq';rw [hw];exact neg_ne_zero.mpr (h _ hq hq')
    exact no_crossing hk hv (by simp) (by norm_num) _ hp hs ((hw _).symm ▸ neg_pos.mpr he)
  exact no_crossing hk h (by simp) (by norm_num) _ hp hs he

theorem clear.support (h : clear f K b) (hk : Guard f K) :
    ∀ p∈closure (inner K),0<ht b p := by
  intro p hp
  by_contra! hn
  have hneg := hn.lt_of_ne (h.avoids hk _ hp)
  let t:=1/(1-ht b p)
  have htop : 1<1-ht b p := by linarith only [hneg]
  have ht' : t∈Ico (0:ℝ) 1 := ⟨(one_div_pos.mpr (zero_lt_one.trans htop)).le,(div_lt_one (zero_lt_one.trans htop)).mpr htop⟩
  have hv : t • p∈inner K := (hk.closure_cases hp).elim (fun hh => inner_scale hh ⟨ht'.1,ht'.2.le⟩)
    (fun hh => rim_inner hh ht')
  apply h.avoids hk _ (subset_closure hv)
  have he : t*(1-ht b p)=1 := div_mul_cancel₀ _ (zero_lt_one.trans htop).ne'
  simp [ht] at he ⊢;linarith only [he]

theorem clear.near (h : clear f K b) (hh : IsCompact (closure (inner K))) :
    ∀ᶠ w : Coeff × ℝ in 𝓝 (f,b),clear w.1 K w.2 := by
  apply hh.eventually_forall_of_forall_eventually
  intro p hp
  by_cases hn : ht b p=0
  · have hv : Continuous (fun z : (Coeff × ℝ) × Plane => wedge (vel z.1.1 z.2) (z.1.2,1)) := by
      unfold wedge vel hom;fun_prop
    filter_upwards [(hv.tendsto ((f,b),p)).eventually (eventually_ne_nhds (h _ hp hn))] with w hh _
    exact hh
  have hv : Continuous (fun z : (Coeff × ℝ) × Plane => ht z.1.2 z.2) := by unfold ht;fun_prop
  filter_upwards [(hv.tendsto ((f,b),p)).eventually (eventually_ne_nhds hn)] with w hh hp
  exact (hh hp).elim

end Chambers.SecPair.Up
