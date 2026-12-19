import CorkTrace261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Basin
open Sheet.Bowing (gloom)
def solved (P:Coeff→Prop):=∀f,P f → (field f).cycles.encard=1 → known f
theorem pair {P Q:Coeff→Prop} {m n:ℕ∞} (h:(ConnectedComponents.mk '' chosen P).encard≤m)
    (k:(ConnectedComponents.mk '' chosen Q).encard≤n):
    (ConnectedComponents.mk '' chosen (fun f=>P f ∨ Q f)).encard≤m+n:=by
  rw [show chosen (fun f=>P f ∨ Q f)=chosen P ∪ chosen Q from rfl,image_union]
  exact (encard_union_le ..).trans (add_le_add h k)
theorem cap:(ConnectedComponents.mk '' chosen known).encard≤6:=by
  have h:=count_chosen (A:=Sheet.Dusk) (fun _ _ h k=>h.join k)
  have i:=count_chosen (A:=Sheet.Flue) (fun _ _ h k=>h.join k)
  have j:=count_chosen (A:=Sheet.BayS) (fun _ _ h k=>h.join k)
  have a:=count_chosen (A:=Sheet.OuterHeat) (fun _ _ h k=>h.join k)
  have b:=count_chosen (A:=Sheet.HighHeat) (fun _ _ h k=>h.join k)
  have c:=count_chosen (A:=Sheet.LowHeat) (fun _ _ h k=>h.join k)
  rw [show (6:ℕ∞)=(1+1)+(1+(1+(1+1))) by norm_num]
  exact pair (pair h i) (pair j (pair a (pair b c)))
theorem squeeze (h:solved gloom) (k:solved snag):Last.tally 1 2 2≤6:=by
  have he:Last.sector 1 2 2⊆chosen known:=by
    intro x hx
    obtain ⟨hh,hc⟩:=records hx
    exact hh.elim id fun hp=>hp.elim (fun hp=>h _ hp hc) (fun hp=>k _ hp hc)
  exact (encard_mono (image_mono he)).trans cap
end Basin
end Chambers.Sct.Inlet
