import ShoalAscent261
/-! No two-orbit label terminates before the
    right-hand endpoint of the order-two surface.
    The proof maximizes A on a compact region. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open Fade (Quint score axis Domain tower canvas cap ink paint above alpha_paint is_tower)
open Fade (lim allowance region inside board budget)
open FourCycles Confinement
variable {u v:Site} {a:Site→Plane} {f:Coeff} {x:ℝ}
open ChamberWeakWall (Wall)
variable {p:Params} {z:Space}
variable {q b C A L:ℝ}
theorem Label.seam {v:Site} (h:Label f v) (hd:Proper v) (hn:¬Wet v):∃ b,Cove.Chart b ∧ Label f (Cove.map b):=by
  obtain ⟨y,hy⟩:=(h.damp hd.2).wall hd.well hn
  have hh:Cove.Seam (decode v) y:=⟨hd.1,hd.2,hy,hy.at_min (hd.well.well hn)⟩
  refine ⟨_,hh.chart,?_⟩
  rw [Cove.map,hh.recover];exact h
theorem Label.wets (h:Label f v) (hw:Proper v):¬Fade.Clean v:=by
  intro hn
  obtain ⟨y,hy,he⟩:=h.damp hw.2
  obtain ⟨hy,he⟩:=hw.well.poly hy.2 he
  exact hn.2.1 _ hy (he.antisymm (hn.1.well.opposite _ hy))
theorem Label.land (h:Label f (tower ((q,C),A))) (hd:Domain ((q,C),A)):
    ∃ b,Cove.Chart b ∧ Label f (Cove.map b):=by
  obtain ⟨hq,hu,hC,hl,hlim⟩:=hd
  obtain ⟨d,u,ε,hk,hr,htop⟩:=Fade.Edge.band hq hu hC
  let b:=max A (lim q-ε/2)
  have ha:A≤b:=le_max_left ..
  have hb:b<lim q:=max_lt hlim (by linarith only [hr])
  obtain ⟨L,hL,hh⟩:=allowance hq hu hl hb
  let R:=region C A b L
  let P(w:Plane):=tower (board q w)
  let S:Set Plane:={w | w∈R ∧ Label f (P w)}
  have hs:S⊆R:=fun _ h=>h.1
  have hc:IsCompact R:=Fade.compact hC hL
  have hd (w:Plane) (hw:w∈R):Domain (board q w):=⟨hq,hu,hC.trans_le hw.1,hl.trans_le hw.2.1.1,hw.2.1.2.trans_lt hb⟩
  have ht:IsClosed S:=by
    apply isClosed_of_closure_subset
    intro w hw
    have hr:=closure_minimal hs hc.isClosed hw
    have hk:ContinuousAt P w:=(hd w hr).smooth.continuousAt.comp (by unfold board;fun_prop)
    exact ⟨hr,Label.limit hk ((mem_closure_iff_frequently.mp hw).mono (fun _ h=>h.2))⟩
  have hp:(C,A)∈S:=⟨⟨le_rfl,⟨le_rfl,ha⟩,by simp [budget]⟩,h⟩
  obtain ⟨w,hw,he⟩:=(hc.of_isClosed_subset ht hs).exists_isMaxOn ⟨_,hp⟩ continuous_snd.continuousOn
  by_cases hn:Wet (P w)
  swap;exact hw.2.seam (on_sheet (hd _ hw.1)) hn
  rcases hw.1.2.1.2.eq_or_lt with hi|hi
  · have hh:lim q-w.2<ε:=by rw [hi];linarith only [le_max_right A (lim q-ε/2),hr]
    exact (hw.2.wets (on_sheet (hd _ hw.1)) (htop _ (hd _ hw.1) hk hw.1.1 hh)).elim
  obtain ⟨X,hX,hY,hf⟩:=hw.2.ascent (hd _ hw.1) hn
  have hg:=hY.trans (hh _ hw.1.2.1 _ (hC.trans_le hw.1.1))
  obtain ⟨t,ht,hf⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (b-w.2) from Ioo_mem_nhdsGT (sub_pos.mpr hi)).and hf).exists
  have hs':(w.1+X*t,w.2+t)∈S:=⟨Fade.inside hC hw.1 ht.1.le (by linarith only [ht.2]) hX hg,hf⟩
  exact ((add_lt_add_left ht.1 w.2).not_ge (by simpa using he hs')).elim
theorem shore (h:Terminal f):∃ b,Cove.Chart b ∧ Label f (Cove.map b):=by
  obtain ⟨v,hd,hh⟩:=entrance h
  rw [←is_tower hd.1] at hh
  exact hh.land hd.domain

end Chambers.Sct.Jump.Shoal
