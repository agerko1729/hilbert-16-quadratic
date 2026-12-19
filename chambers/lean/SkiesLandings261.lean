import SkiesRemainder261

/-! Single-orbit coverage reduces to the connection of
the middle-mark sheets to the mixed eastern one. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median
open Chambers.Affine Wheel Trine
variable {w z : Data} {x y : Family} {f g k : Coeff}
def Access (f g : Coeff) := ∃i,JoinedIn U (orient i f) g
theorem Access.from_join (h : JoinedIn U f g) : Access f g := ⟨(false,false),h⟩
theorem Access.frame {M : Matrix2} {u : Plane} (h : Pushes M u f g) (hg : g∈U) : Access g f := by
  rcases frame_join h (h.regular.mp hg) with hj|hj
  · exact .from_join hj.symm
  exact ⟨(false,true),hj.symm⟩
theorem Access.symm (h : Access f g) : Access g f := by
  obtain ⟨i,h⟩ := h
  exact ⟨i,by simpa only [orient_twice] using orient_joined i h.symm⟩
theorem orient_add (i j : Bool×Bool) (f : Coeff) :
    orient i (orient j f)=orient (xor i.1 j.1,xor i.2 j.2) f := by
  rcases i with ⟨(_|_),(_|_)⟩ <;> rcases j with ⟨(_|_),(_|_)⟩ <;> simp [orient,reflect_neg,reflect_twice]
theorem Access.trans (h : Access f g) (l : Access g k) : Access f k := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,l⟩ := l
  have hu := (orient_joined j h).trans l
  rw [orient_add] at hu
  exact ⟨_,hu⟩
theorem Access.equal (h : Access x.val y.val) : ConnectedComponents.mk x=ConnectedComponents.mk y :=
  same (j:=(false,false)) h.choose_spec
def Anchor (w : Data) := w.Roots ∧ w.f∈U ∧ w.Right ∧ ¬w.Left ∧ w.d<0
def Landing (w : Data) := ∃z,Anchor z ∧ Access w.f z.f
def Port (x : Family) := ∃w,Anchor w ∧ Access x.val w.f
theorem Anchor.joined (h : Anchor w) (g : Anchor z) : JoinedIn U w.f z.f :=
  h.1.end_join g.1 h.2.1 g.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 g.2.2.1 g.2.2.2.1 g.2.2.2.2
theorem Landing.prepend (h : Landing z) (g : Access w.f z.f) : Landing w :=
  ⟨_,h.choose_spec.1,g.trans h.choose_spec.2⟩
theorem Port.east (h : East x false) : Port x := by
  obtain ⟨i,w,h,hd⟩ := h
  exact ⟨_,⟨h.roots,h.regular,Binest.occ_present h.occ,h.no_left,hd⟩,i,h.joined⟩
theorem Port.equal (h : Port x) (g : Port y) : ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨w,hw,hh⟩ := h
  obtain ⟨z,hz,hg⟩ := g
  exact (hh.trans ((Access.from_join (hw.joined hz)).trans hg.symm)).equal

def Reaches := ∀w,Hub 1 w→test w≠0→Landing w
theorem Reaches.at (he : Reaches) (h : Hub 1 w) : Landing w := by
  by_cases hg : test w=0
  · obtain ⟨z,hz,hj,_,hu⟩ := h.tilted zero_lt_one hg.ge
    exact (he z hz hu.ne').prepend (.from_join hj)
  exact he w h hg
theorem Reaches.port (he : Reaches) (h : Middle x) (hg : x∈Last.sector 1 3 1) : Port x := by
  obtain ⟨w,hw,hb⟩ := pilot h hg
  obtain ⟨z,hz,hv⟩ := he.at hw
  exact ⟨_,hz,(show Access x.val w.f from hb).trans hv⟩
theorem Reaches.bound (he : Reaches) : Last.tally 1 3 1≤4 := by
  let c := fun (p : Family→Prop)=>ConnectedComponents.mk '' {x|p x}
  have hv (p : Family→Prop) (hp : ∀x y,p x→p y→ConnectedComponents.mk x=ConnectedComponents.mk y) :
      (c p).encard≤1 := by
    apply encard_le_one_iff_subsingleton.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩;exact hp x y hx hy
  let p := fun x=>East x true
  let q := fun x=>West x false
  let r := fun x=>West x true
  have h : ConnectedComponents.mk '' Last.sector 1 3 1 ⊆ (c p ∪ c q) ∪ (c r ∪ c Port) := by
    rintro _ ⟨x,hx,rfl⟩
    rcases (pop hx).cases with m|m|m|m|m
    · exact .inr (.inr ⟨x,he.port m hx,rfl⟩)
    · exact .inr (.inl ⟨x,m,rfl⟩)
    · exact .inl (.inr ⟨x,m,rfl⟩)
    · exact .inl (.inl ⟨x,m,rfl⟩)
    exact .inr (.inr ⟨x,Port.east m,rfl⟩)
  have a := add_le_add (hv p (fun _ _=>East.join)) (hv q (fun _ _=>West.mixed))
  have b := add_le_add (hv r (fun _ _=>West.join)) (hv Port (fun _ _=>Port.equal))
  exact (encard_mono h).trans ((encard_union_le _ _).trans ((add_le_add
    ((encard_union_le _ _).trans a) ((encard_union_le _ _).trans b)).trans (by norm_num)))
end Chambers.Skies.Median