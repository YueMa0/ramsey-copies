/- The graphs on the new points for q = 157 and q = 241 (lemma A of Boost.lean).
   Bit n*i+j of R is 1 when the points i and j are joined in red; bit v of the a-th entry of S is 1 when the point v has the label a. -/

namespace Copies.New

/-- 11 points, 10 labels, d = 3, c = 11, f = 1. -/
def R157_10 : Nat := 0xffeffeffeffeffeffeffeffeffeffe
def S157_10 : List Nat := [0x401,
  0x2,
  0x4,
  0x8,
  0x10,
  0x20,
  0x40,
  0x80,
  0x100,
  0x200]

/-- 12 points, 9 labels, d = 4, c = 12, f = 1. -/
def R241_9 : Nat := 0x7ffbffdffefff7ffbffdffefff7ffbffdffe
def S241_9 : List Nat := [0x201,
  0x402,
  0x804,
  0x8,
  0x10,
  0x20,
  0x40,
  0x80,
  0x100]

/-- 50 points, 10 labels, d = 4, c = 12, f = 2, points renumbered. -/
def R241_10 : Nat := 0x7ffedd5f5ff6effdeddf3bbdfdfffffff62167bffed3fa9bdff7ff7b6fcf7b7efbf5bfdcf5bfdffefc56fdfbfbf7babeb5dfff7fddacdfb3bfefbf77f739affdbfad7ecdefefbfe69f76efbff7eeef357dfff6dfdbfdde4fefdbff957bf5fefbefcedceff7fb7fbeb9a7ebff6fefff7227b7fdffbec6f7f3dfbfebeaafabfff7dbdd6f7df3beff3ff966f2ffdfffb5d7ab5ffbf7feec37fbff77bdafff9bcfeeddbfd7d9ff7dfb3b9fd18fffbfebbbfdceff76fbf57fff31eefff72bd7dfafdbbfeebdfdafdbfd7b59f5ffbf7febfbbd9fd76ff7c772df7ffdfdde137f7fffbff7cbf0ff9ff7eff6ffdb717effefe87177ffdffe3e7f3ebffbf7d6f2d5feff7ff7db1b97ffeffd9dfbdfa9fdfffefc0dbddfbf0a3f7bf7fff7fddaabb7dffeffff3b9d3cefdd6e7effa3fffbd7f9d4b7bfff7f4eeebeeeffe
def S241_10 : List Nat := [0x100400000a8e0,
  0x4a0140308000,
  0x8800a400908,
  0x40c02901040,
  0x8b84014000,
  0x200040100420e,
  0x2900014880400,
  0x2100000d0230,
  0x326000020003,
  0x1801060460000]

/-- 88 points, 11 labels, d = 4, c = 12, f = 3, points renumbered. -/
def R241_11 : Nat := 0x7fdff7d7a7aebdbef09b6ebfff57ffe2bf7a95d4a5dedfffed77d9f77b33314f1deffef6e3fb5beb82fe91fdf7fffbbff7c994ccbf41bffbff7ddfa6c35fd64debabfdfdee7fa71eee8aedd7b3feffadbf6759cbafcc6afdff77f7e7bfcce2d97daacfffb9ff7d9bdff3580df6ed7fcfeef6fdc1ebfdb55c1bffcedfdd46f7d79abea3fcff77bafb79760fe33c7dfaffbbfbbc4aefae3edf9b96fdbdfdebf5ef7ef6dc7904efeebf7f7cf67e874bdee6bbff7fdbed7e8d3fab9b71fef6bfecaeeffd7adf2551bfefdfbddd6bbd45995ff5dcdfefebb7bf95f43fadb62f7ff7fefbb497ff0b2d73f7f3fb7abd4d7f356faf74dafdfdf9faf7a7252fb6feedd7feef6efec77f5beac2ddbefb76df6aa5dcfefb4ef6fbdfbe3bbcb1bf7dad637bef7fddfa792f9a537cd7ef7daeefdfb7bf9f2316734f5fff77f59d5c4b8fbff5eff569fbdfe3fbdc83dee3ffab9ddd7fbcd0edfd8dcfffdbb33efffe7ceee0c6edfee2febd7fbf7ff082723f793fabbfbef15edbb2dcdfdfabdf6bdd7ecef7f5a0f638eb3effeffbfe6139debe30edeff7f7fe2f6b3bfadc8fb3f59ffbedfdd9f7d298dfd45bf7ddf3f5dceed0efbbeabcdfbefdf96dbcceadecf75b5fdf5ffeeb970cad3dffe7a57fafc74fe576fce01ffbf7ff5e35767afbde73599b7bfbaffbeb3a74fbdbc6f5ebbdf7e9eed92bfde2dfdf5badfbf67be7e35cf65ff395bafdff67cb73e67d76763cd7defb759777bd9bf4fbd637df76fdf5972777f3450ff7dfbefbcef6a9f2e766f59fbfdbb8fede0fec537c5fd7b7edf5f6cd6ff72fe43dfd9b77b3d3dfb58e1fffb9fee6daefe7b33777ff0f34f8d7edb3577efeb578fff48f7b3aff2a7ff9dfbb18f7e698ff7ff6775b0cea798fffffd5bddff98ba12edf43b9bfffdffafd3be4f6ddf4e625fbef76ffdb8bf4c9ff4fdce5f7ffbf49cd27bfd7236b95fbefefe7b71fc97968fe4fbdfb7bfb61a9af5a7dd7dffeff7e5bdb36e08fe7cffcef77d5fdd78745e3266efeffbdff6fbab896d37f74b5bfdff77ef8be71e27db9bafbeffd3f1fdfffca1b3a616f77fbfb5ffe56ca27c5f6ddfbf79f1815dfbcceb77fffbdfddb2ee5ff7e3ccf8e4ffebfbed6d597cf7f24fc7cff7fae2f6b21a5df777bf7febfaf45da5fe8a87f47ff7fcfff926fa2bcde73effbffcf7ba5afbdee59a83b7f5bf7ff62697e7f51d1fbbdf7fbffa7d5a79d9d6fef9f6dfdf6fe1efcca002f9dfefffeff5fdd332f7ffb4b568fef7fd1d9efff6a7e139fea3fbf9f59be5db3dbdf26f9ffd77b3cfe38fc7d0fb3bf3feffdf80283dffd73fbfffdd5f9d736abfbefbe04f5effbcead1bf6f232b6f77ffff53fe0e87fc399fdffde7dfe
def S241_11 : List Nat := [0x14c4242a0000848424000,
  0x852080005101008003a044,
  0xc2000888228082810c02,
  0x2012a080220012600404c0,
  0x280011440108c2008018c,
  0x68002c400402440020300a,
  0x4011012201083010881030,
  0xa0010001c540314400021,
  0x100504a100a50009200101,
  0x1428120402086007100200,
  0x8000481900c0010014ca10]

end Copies.New
