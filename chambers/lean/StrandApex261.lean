import StrandTariff261

/-! No two-orbit label terminates before the
    right-hand endpoint of the order-two surface.
    The proof maximizes A on a compact region. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Fade
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
variable {q b C A L:ℝ}
def board (q:ℝ) (w:Plane):Space:=((q,w.1),w.2)
def budget (C A L t:ℝ):=(1+C)*Real.exp (L*(t-A))
def region (C A b L:ℝ):Set Plane:={w | C≤w.1 ∧ w.2∈Icc A b ∧ 1+w.1≤budget C A L w.2}
theorem compact (hC:0<C) (hL:0<L):IsCompact (region C A b L):=by
  have hc:Continuous (fun w:Plane=>budget C A L w.2):=by unfold budget;fun_prop
  have hd:IsClosed (region C A b L):=(isClosed_le continuous_const continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd).inter (isClosed_le (continuous_const.add continuous_fst) hc))
  have ht:IsCompact (Icc C (budget C A L b) ×ˢ Icc A b):=isCompact_Icc.prod isCompact_Icc
  apply ht.of_isClosed_subset hd
  intro w hw
  refine ⟨⟨hw.1,?_⟩,hw.2.1⟩
  apply ((le_add_of_nonneg_left zero_le_one).trans hw.2.2).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hw.2.1.2 _) hL.le)) (add_pos one_pos hC).le

theorem inside {w:Plane} {X t:ℝ} (hC:0<C) (hw:w∈region C A b L)
    (ht:0≤t) (hlim:w.2+t≤b) (hX:0≤X) (hXL:X≤L*(1+w.1)):(w.1+X*t,w.2+t)∈region C A b L:=by
  refine ⟨hw.1.trans (le_add_of_nonneg_right (mul_nonneg hX ht)),
    ⟨hw.2.1.1.trans (le_add_of_nonneg_right ht),hlim⟩,?_⟩
  change 1+(w.1+X*t)≤budget C A L (w.2+t)
  have hm:0<1+w.1:=add_pos one_pos (hC.trans_le hw.1)
  calc
    _ ≤ (1+w.1)*(L*t+1):=by linarith only [mul_le_mul_of_nonneg_right hXL ht]
    _ ≤ (1+w.1)*Real.exp (L*t):=mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hm.le
    _ ≤ budget C A L w.2*Real.exp (L*t):=mul_le_mul_of_nonneg_right hw.2.2 (Real.exp_pos _).le
    _ = _:=by unfold budget;rw [mul_assoc,←Real.exp_add,show L*(w.2-A)+L*t=L*(w.2+t-A) by ring]

theorem Label.limit {Y:Type*} [TopologicalSpace Y] {P:Y→Site} {y:Y} (hc:ContinuousAt P y)
    (hs:∃ᶠ w in 𝓝 y,Label f (P w)):Label f (P y):=by
  obtain ⟨w,hw⟩:=hs.exists
  refine ⟨hw.1,?_⟩
  rw [←closure_closure]
  exact mem_closure_iff_frequently.mpr (hc.tendsto.frequently (hs.mono fun _ h=>h.2))

theorem Label.reaches (h:Label f (tower ((q,C),A))) (hd:Domain ((q,C),A)) (ha:A≤b) (hb:b<lim q):
    ∃ y,C≤y ∧ Label f (tower ((q,y),b)):=by
  obtain ⟨hq,hu,hC,hl,_⟩:=hd
  obtain ⟨L,hL,hh⟩:=allowance hq hu hl hb
  let R:=region C A b L
  let P(w:Plane):=tower (board q w)
  let S:Set Plane:={w | w∈R ∧ Label f (P w)}
  have hs:S⊆R:=fun _ h=>h.1
  have hc:IsCompact R:=compact hC hL
  have hd (w:Plane) (hw:w∈R):Domain (board q w):=⟨hq,hu,hC.trans_le hw.1,hl.trans_le hw.2.1.1,hw.2.1.2.trans_lt hb⟩
  have ht:IsClosed S:=by
    apply isClosed_of_closure_subset
    intro w hw
    have hr:=closure_minimal hs hc.isClosed hw
    have hk:ContinuousAt P w:=(hd w hr).smooth.continuousAt.comp (by unfold board;fun_prop)
    exact ⟨hr,Label.limit hk ((mem_closure_iff_frequently.mp hw).mono (fun _ h=>h.2))⟩
  have hp:(C,A)∈S:=⟨⟨le_rfl,⟨le_rfl,ha⟩,by simp [budget]⟩,h⟩
  obtain ⟨w,hw,he⟩:=(hc.of_isClosed_subset ht hs).exists_isMaxOn ⟨_,hp⟩ continuous_snd.continuousOn
  rcases hw.1.2.1.2.eq_or_lt with hi|hi
  · rw [←hi];exact ⟨w.1,hw.1.1,hw.2⟩
  obtain ⟨X,hX,hY,hf⟩:=hw.2.ascent (hd _ hw.1)
  have hg:=hY.trans (hh _ hw.1.2.1 _ (hC.trans_le hw.1.1))
  obtain ⟨t,ht,hf⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (b-w.2) from Ioo_mem_nhdsGT (sub_pos.mpr hi)).and hf).exists
  have hs':(w.1+X*t,w.2+t)∈S:=⟨inside hC hw.1 ht.1.le (by linarith only [ht.2]) hX hg,hf⟩
  exact ((add_lt_add_left ht.1 w.2).not_ge (by simpa using he hs')).elim
end Chambers.Sct.Jump.Fade
